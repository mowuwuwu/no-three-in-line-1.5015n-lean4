"""
Audit Risk A (Tier-1 Joint Survival) on the ACTUAL (W_P, W_C) Corner-to-Corner
Concave L-Wavefront schedule at n = 800 and n = 1200!
Tests both:
  1. Exact 3-state closed-form Tier-1 ODE: mu(u) = 2 - (2+u)e^{-u}, psi(u) = (1+u)e^{-u}
  2. Joint Tier-1 survival across all 4 directions {(1,0),(0,1),(1,1),(1,-1)} vs product!
"""
import math
import time
import numpy as np

W_P = np.array([
     0.9131,  1.7053, -0.6290, -0.0757, -1.1333,  0.3226,  0.0646,
    -0.4592, -0.6003,  0.4163, -0.0321,  0.8028, -0.7833,  0.2929,
])
W_C = np.array([
     2.5801, -0.1041,  0.2167, -0.5210,  1.1044,  0.5281,  0.4411,
     1.4465,  0.8382, -0.2711,  0.4756,  1.2911,  0.1867,  2.2410,
])


def solve_u_from_mu(mu):
    if mu <= 1e-12:
        return 0.0
    if mu >= 1.999999:
        return 20.0
    lo, hi = 0.0, 20.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if 2.0 - (2.0 + mid) * math.exp(-mid) < mu:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def psi_from_mu(mu):
    u = solve_u_from_mu(mu)
    return (1.0 + u) * math.exp(-u)


def build_corner_L_schedule(M=40, NS=64, a_lim=0.98, rc_lim=1.98):
    h = 1.0 / M
    xs = (np.arange(M) + 0.5) * h
    ys = (np.arange(M) + 0.5) * h
    X, Y = np.meshgrid(xs, ys, indexing="ij")
    S = (X + Y) - 1.0
    D2 = (X - Y) ** 2
    feats = [
        np.ones_like(S), S, D2, S**2, S*D2, D2**2,
        S**3, (S**2)*D2, S*(D2**2), S**4,
        D2**3, (S**2)*(D2**2), (S**3)*D2, S**5,
    ]
    prio = sum(wi * fi for wi, fi in zip(W_P, feats))
    cap_f = np.clip(sum(wi * fi for wi, fi in zip(W_C, feats)), 0.0, 12.0)
    pairs = sorted([(ix, iy) for ix in range(M) for iy in range(ix, M)],
                   key=lambda p: prio[p[0], p[1]])
    slopes = -1.0 + (np.arange(NS) + 0.5) * (2.0 / NS)
    coeff = (3.0 / (math.pi ** 2)) * (2.0 / NS)
    ka = np.arange(M)

    def a_at(rho, ix, iy):
        yk = ys[iy] + slopes[:, None] * (xs - xs[ix])[None, :]
        iy_k = np.floor(yk * M).astype(np.int32)
        v1 = (iy_k >= 0) & (iy_k < M)
        s1 = (np.where(v1, rho[ka[None, :], np.where(v1, iy_k, 0)], 0.0).sum(axis=1) * h) ** 2
        xk = xs[ix] + slopes[:, None] * (ys - ys[iy])[None, :]
        ix_k = np.floor(xk * M).astype(np.int32)
        v2 = (ix_k >= 0) & (ix_k < M)
        s2 = (np.where(v2, rho[np.where(v2, ix_k, 0), ka[None, :]], 0.0).sum(axis=1) * h) ** 2
        return (s1.sum() + s2.sum()) * coeff

    rho = np.zeros((M, M))
    order = []
    for ix, iy in pairs:
        c_lim = cap_f[ix, iy]
        if c_lim <= 1e-6:
            continue
        r_rem = (rc_lim - rho[:, iy].sum() * h) / h
        c_rem = (rc_lim - rho[ix, :].sum() * h) / h
        cap = min(c_lim, r_rem, c_rem)
        if cap <= 1e-6 or a_at(rho, ix, iy) >= a_lim:
            continue
        rho[ix, iy] += cap
        if ix != iy:
            rho[iy, ix] += cap
        if a_at(rho, ix, iy) <= a_lim:
            dr = cap
        else:
            rho[ix, iy] -= cap
            if ix != iy:
                rho[iy, ix] -= cap
            lo, hi = 0.0, cap
            for _ in range(8):
                mid = 0.5 * (lo + hi)
                rho[ix, iy] += mid
                if ix != iy:
                    rho[iy, ix] += mid
                if a_at(rho, ix, iy) <= a_lim:
                    lo = mid
                else:
                    hi = mid
                rho[ix, iy] -= mid
                if ix != iy:
                    rho[iy, ix] -= mid
            dr = lo
            rho[ix, iy] += dr
            if ix != iy:
                rho[iy, ix] += dr
        if dr > 1e-9:
            order.append((ix, iy, dr))
            if ix != iy:
                order.append((iy, ix, dr))
    return rho, order


def run_audit_n(n=1000, M=40, seed=42):
    t0 = time.time()
    rng = np.random.default_rng(seed)
    rho, order = build_corner_L_schedule(M=M, a_lim=0.98, rc_lim=1.98)
    print(f"Schedule (W_P, W_C) M={M}: mass={np.sum(rho)/(M*M):.5f}, max_rho={np.max(rho):.2f}", flush=True)

    open_mask = np.ones((n, n), dtype=np.bool_)
    chosen = []
    row_cnt = np.zeros(n, dtype=np.int32)
    col_cnt = np.zeros(n, dtype=np.int32)
    dplus_cnt = np.zeros(2 * n - 1, dtype=np.int32)
    dminus_cnt = np.zeros(2 * n - 1, dtype=np.int32)

    def add_point(px, py):
        open_mask[px, py] = False
        for qx, qy in chosen:
            dx, dy = px - qx, py - qy
            g = math.gcd(abs(dx), abs(dy))
            sx, sy = dx // g, dy // g
            x, y = qx + sx, qy + sy
            while 0 <= x < n and 0 <= y < n:
                open_mask[x, y] = False
                x += sx
                y += sy
            x, y = qx - sx, qy - sy
            while 0 <= x < n and 0 <= y < n:
                open_mask[x, y] = False
                x -= sx
                y -= sy
        chosen.append((px, py))
        row_cnt[py] += 1
        col_cnt[px] += 1
        dplus_cnt[px - py + (n - 1)] += 1
        dminus_cnt[px + py] += 1

    xs = np.arange(n)[:, None]
    ys = np.arange(n)[None, :]
    checkpoints = [int(0.8 * n), int(1.1 * n), int(1.3 * n), int(1.42 * n)]
    cp_idx = 0

    # Fractional target accumulation across cells
    carry = 0.0
    for bi, bj, target_density in order:
        x0, x1 = (bi * n) // M, ((bi + 1) * n) // M
        y0, y1 = (bj * n) // M, ((bj + 1) * n) // M
        want = target_density * n / (M * M) + carry
        k_pts = int(want)
        carry = want - k_pts
        for _ in range(k_pts):
            sub = open_mask[x0:x1, y0:y1]
            pts = np.argwhere(sub)
            if len(pts) == 0:
                break
            p = pts[rng.integers(len(pts))]
            add_point(x0 + int(p[0]), y0 + int(p[1]))
            if cp_idx < len(checkpoints) and len(chosen) == checkpoints[cp_idx]:
                # Evaluate inside the active top-right sub-square [0.75, 0.95]^2 (still unfilled ahead of wavefront!)
                tx0, tx1 = int(0.75 * n), int(0.95 * n)
                ty0, ty1 = int(0.75 * n), int(0.95 * n)
                r_ok = (row_cnt <= 1)[None, ty0:ty1]
                c_ok = (col_cnt <= 1)[tx0:tx1, None]
                p_ok = (dplus_cnt[xs[tx0:tx1, :] - ys[:, ty0:ty1] + (n - 1)] <= 1)
                m_ok = (dminus_cnt[xs[tx0:tx1, :] + ys[:, ty0:ty1]] <= 1)
                emp_r, emp_c, emp_p, emp_m = np.mean(r_ok), np.mean(c_ok), np.mean(p_ok), np.mean(m_ok)
                emp_joint = float(np.mean(r_ok & c_ok & p_ok & m_ok))
                prod_emp = float(emp_r * emp_c * emp_p * emp_m)
                mu_r = float(np.mean(row_cnt[ty0:ty1]))
                mu_c = float(np.mean(col_cnt[tx0:tx1]))
                mu_p = float(np.mean(dplus_cnt[xs[tx0:tx1, :] - ys[:, ty0:ty1] + (n - 1)]))
                mu_m = float(np.mean(dminus_cnt[xs[tx0:tx1, :] + ys[:, ty0:ty1]]))
                prod_ode = psi_from_mu(mu_r) * psi_from_mu(mu_c) * psi_from_mu(mu_p) * psi_from_mu(mu_m)
                print(f"[n={n} |S|={len(chosen):4d} ({len(chosen)/n:.3f}n)] Box [0.75,0.95]^2:", flush=True)
                print(f"  mu=(r={mu_r:.3f}, c={mu_c:.3f}, +45={mu_p:.3f}, -45={mu_m:.3f})", flush=True)
                print(f"  psi_emp=({emp_r:.3f}, {emp_c:.3f}, {emp_p:.3f}, {emp_m:.3f}) prod_emp={prod_emp:.4f} prod_ODE={prod_ode:.4f}", flush=True)
                print(f"  JOINT={emp_joint:.4f} | JOINT/prod_emp={emp_joint/max(prod_emp,1e-9):.4f} | JOINT/prod_ODE={emp_joint/max(prod_ode,1e-9):.4f}", flush=True)
                cp_idx += 1

    print(f"Done Pass-1 n={n}: |S|={len(chosen)} ({len(chosen)/n:.4f}n) ({time.time()-t0:.1f}s)", flush=True)


if __name__ == "__main__":
    run_audit_n(n=1000, M=40, seed=42)

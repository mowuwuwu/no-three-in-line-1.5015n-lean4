"""
100% ZERO-GPU, ZERO-THIRD-PARTY-DEPENDENCY INDEPENDENT CPU VERIFIER
for the Continuous Concave L-Wavefront Radon Certificate on [0, 1]^2.

Uses ONLY the Python 3 standard library (`fractions`, `decimal`, `gzip`, `json`, `hashlib`).
NO CUDA, NO NVIDIA GPU, NO NumPy, NO CuPy, NO heuristic density generator!

What it independently verifies directly from static files:
  1. Loads `rho_int` directly from `certificate_continuous_M96_hw_iv_rigorous.json` and
     verifies its SHA-256 digest (`a4f6572756b45ab8ec28258ba77222bc3a50de078b4f5ded8daece329e8daab2`).
  2. Exact `fractions.Fraction` verification of:
     - Global Hessian bound H_BOUND = 128 (`2*(18.6164 + 17.6268 + 27.6810) = 127.8484 < 128`),
     - Total mass `I[rho*] = 144193/96000 > 3/2 + 1/500`,
     - Max density `B = 1459/500 = 2.918 < 3`,
     - All Tier-1 line loads (horizontal, vertical, +45 deg, -45 deg) `<= 190037/96000 < 2`.
  3. Loads ALL 621,753 dyadic leaves `(depth, ix, iy, Ks)` from `certificate_leaves_M96_621753.csv.gz`
     and verifies in exact `fractions.Fraction`:
     - Prefix-free quadtree disjointness (zero interior overlaps),
     - Exact upper-triangle area `== 1/2`,
     - Exact reflected full-square `[0, 1]^2` area `== 1` (diagonal leaves counted once).
  4. Independent CPU IEEE-754 Decimal Directed-Rounding Interval Verification (`decimal.ROUND_CEILING` /
     `decimal.ROUND_FLOOR` at 28 significant digits — completely independent of NVIDIA CUDA and binary
     floating-point hardware!) on:
     - Default: the top `--top N` worst leaves + `--sample K` deterministic stratified leaves across all depths;
     - Full exhaustive mode: `--all` verifies all 621,753 leaves on CPU (or use `verify_certificate_cpu_fenv.c`
       with `gcc -O2 -frounding-math` for native C99 `<fenv.h>` speed).
"""
import argparse
import gzip
import hashlib
import json
import math
import time
from decimal import Decimal, Context, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
from pathlib import Path

W_P_NUM = [
     9131,  17053,  -6290,   -757, -11333,   3226,    646,
    -4592,  -6003,   4163,   -321,   8028,  -7833,   2929,
]
W_P_DEN = 10000
MONOMS = [
    (0, 0), (1, 0), (0, 2), (2, 0), (1, 2), (0, 4),
    (3, 0), (2, 2), (1, 4), (4, 0),
    (0, 6), (2, 4), (3, 2), (5, 0),
]
H_BOUND_INT = 128
THREE_OVER_PI_SQ_FRAC = Fraction(303963551, 10**9)
EXPECTED_RHO_SHA256 = "a4f6572756b45ab8ec28258ba77222bc3a50de078b4f5ded8daece329e8daab2"
EXPECTED_KS = (128, 256, 256, 512, 512, 1024, 2048, 2048, 4096)

CTX_UP = Context(prec=28, rounding=ROUND_CEILING)
CTX_DN = Context(prec=28, rounding=ROUND_FLOOR)
W_P_DEC = [Decimal(num) / Decimal(W_P_DEN) for num in W_P_NUM]  # EXACT finite decimals!
D0 = Decimal(0)
D1 = Decimal(1)
D2 = Decimal(2)
D_HBOUND = Decimal(H_BOUND_INT)
D_COEFF_UP = CTX_UP.divide(Decimal(303963551), Decimal(10**9))


def iv_add(a, b):
    return (CTX_DN.add(a[0], b[0]), CTX_UP.add(a[1], b[1]))


def iv_sub(a, b):
    return (CTX_DN.subtract(a[0], b[1]), CTX_UP.subtract(a[1], b[0]))


def iv_mul(a, b):
    lo = min(
        CTX_DN.multiply(a[0], b[0]),
        CTX_DN.multiply(a[0], b[1]),
        CTX_DN.multiply(a[1], b[0]),
        CTX_DN.multiply(a[1], b[1]),
    )
    hi = max(
        CTX_UP.multiply(a[0], b[0]),
        CTX_UP.multiply(a[0], b[1]),
        CTX_UP.multiply(a[1], b[0]),
        CTX_UP.multiply(a[1], b[1]),
    )
    return (lo, hi)


def iv_div_pos(a, denom_lo, denom_hi):
    lo = min(CTX_DN.divide(a[0], denom_lo), CTX_DN.divide(a[0], denom_hi))
    hi = max(CTX_UP.divide(a[1], denom_lo), CTX_UP.divide(a[1], denom_hi))
    return (lo, hi)


def eval_T_box_dec_iv(x0_iv, y0_iv, dx_hi, dy_hi):
    """100% rigorous IEEE-754 Decimal directed-rounding enclosure [T_min, T_max] on box."""
    S = iv_sub(iv_add(x0_iv, y0_iv), (D1, D1))
    D = iv_sub(x0_iv, y0_iv)
    Sp = [(D1, D1), S]
    for _ in range(4):
        Sp.append(iv_mul(Sp[-1], S))
    Dp = [(D1, D1), D]
    for _ in range(5):
        Dp.append(iv_mul(Dp[-1], D))

    val = (D0, D0)
    dS = (D0, D0)
    dD = (D0, D0)
    for w, (p, q) in zip(W_P_DEC, MONOMS):
        w_iv = (w, w)
        val = iv_add(val, iv_mul(w_iv, iv_mul(Sp[p], Dp[q])))
        if p > 0:
            wp = Decimal(p) * w
            dS = iv_add(dS, iv_mul((wp, wp), iv_mul(Sp[p - 1], Dp[q])))
        if q > 0:
            wq = Decimal(q) * w
            dD = iv_add(dD, iv_mul((wq, wq), iv_mul(Sp[p], Dp[q - 1])))
    Tx = iv_add(dS, dD)
    Ty = iv_sub(dS, dD)
    tx_hi = max(abs(Tx[0]), abs(Tx[1]))
    ty_hi = max(abs(Ty[0]), abs(Ty[1]))
    dmax = dx_hi if dx_hi >= dy_hi else dy_hi
    rad_hi = CTX_UP.add(
        CTX_UP.add(CTX_UP.multiply(tx_hi, dx_hi), CTX_UP.multiply(ty_hi, dy_hi)),
        CTX_UP.multiply(D_HBOUND, CTX_UP.multiply(dmax, dmax)),
    )
    return CTX_DN.subtract(val[0], rad_hi), CTX_UP.add(val[1], rad_hi)


def verify_exact_hessian_and_density(rho_int, M=96, Q_SCALE=1000):
    max_SS = max_SD = max_DD = Fraction(0)
    for num, (p, q) in zip(W_P_NUM, MONOMS):
        w = Fraction(abs(num), W_P_DEN)
        if p >= 2:
            max_SS += w * p * (p - 1)
        if p >= 1 and q >= 1:
            max_SD += w * p * q
        if q >= 2:
            max_DD += w * q * (q - 1)
    h_tot = 2 * (max_SS + max_SD + max_DD)
    assert h_tot < Fraction(H_BOUND_INT)

    assert len(rho_int) == M and all(len(row) == M for row in rho_int)
    for a in range(M):
        for b in range(M):
            assert rho_int[a][b] == rho_int[b][a] and rho_int[a][b] >= 0

    mass = Fraction(sum(sum(row) for row in rho_int), M * M * Q_SCALE)
    max_B = Fraction(max(max(row) for row in rho_int), Q_SCALE)
    row_max = max(Fraction(sum(rho_int[a][b] for a in range(M)), M * Q_SCALE) for b in range(M))
    col_max = max(Fraction(sum(rho_int[a][b] for b in range(M)), M * Q_SCALE) for a in range(M))
    dp_max = max(
        Fraction(sum(rho_int[a][a + k] for a in range(M) if 0 <= a + k < M), M * Q_SCALE)
        for k in range(-(M - 1), M)
    )
    dm_max = max(
        Fraction(sum(rho_int[a][k - a] for a in range(M) if 0 <= k - a < M), M * Q_SCALE)
        for k in range(0, 2 * M - 1)
    )
    assert mass == Fraction(144193, 96000)
    assert max_B == Fraction(1459, 500)
    assert row_max == Fraction(190037, 96000) and col_max == row_max
    assert dp_max == Fraction(109612, 96000) and dm_max == Fraction(166770, 96000)
    return h_tot, mass, max_B, row_max, dp_max, dm_max


def verify_leaf_dec_iv(rho_dec, tmin96_lo, tmax96_hi, tmin1536_cache, M, SUB, depth, ix, iy, Ks):
    """Independent CPU IEEE-754 Decimal directed-rounding upper bound on one dyadic leaf."""
    assert isinstance(depth, int) and 0 <= depth < len(EXPECTED_KS), f"Invalid depth={depth}"
    assert isinstance(Ks, int) and Ks > 0 and (Ks & (Ks - 1)) == 0 and Ks <= 4096, f"Invalid Ks={Ks}"
    N = 16 << depth
    assert isinstance(ix, int) and isinstance(iy, int) and 0 <= ix <= iy < N, f"Invalid cell ({ix},{iy}) for N={N}"
    dN = Decimal(N)
    # Exact dyadic intervals in Decimal (28 digits covers 2^-12 = 0.000244140625 EXACTLY!)
    x0_lo = CTX_DN.divide(Decimal(2 * ix + 1), Decimal(2 * N))
    x0_hi = CTX_UP.divide(Decimal(2 * ix + 1), Decimal(2 * N))
    y0_lo = CTX_DN.divide(Decimal(2 * iy + 1), Decimal(2 * N))
    y0_hi = CTX_UP.divide(Decimal(2 * iy + 1), Decimal(2 * N))
    dx_hi = CTX_UP.divide(D1, Decimal(2 * N))
    _, tmax_hi = eval_T_box_dec_iv((x0_lo, x0_hi), (y0_lo, y0_hi), dx_hi, dx_hi)

    dM = Decimal(M)
    cx0_iv = iv_mul((x0_lo, x0_hi), (dM, dM))
    cy0_iv = iv_mul((y0_lo, y0_hi), (dM, dM))
    hx0_hi = CTX_UP.multiply(dx_hi, dM)
    ds_lo = CTX_DN.divide(D1, Decimal(Ks))
    ds_hi = CTX_UP.divide(D1, Decimal(Ks))
    h_up = CTX_UP.divide(D1, dM)
    inv_sub = Decimal(1) / Decimal(SUB)  # 0.0625 EXACT
    MF = M * SUB
    dMF = Decimal(MF)
    half_h_sub_hi = CTX_UP.divide(Decimal("0.5"), dMF)

    total_sum = D0
    for k in range(Ks):
        # s0 = -1 + (2k+1)/Ks (exact in 28-digit decimal since Ks <= 4096!)
        num_s = Decimal(2 * k + 1 - Ks)
        s0_iv = (CTX_DN.divide(num_s, Decimal(Ks)), CTX_UP.divide(num_s, Decimal(Ks)))
        abs_s_lo = min(abs(s0_iv[0]), abs(s0_iv[1]))
        abs_s_hi = max(abs(s0_iv[0]), abs(s0_iv[1]))

        for d in range(2):
            cx_iv, cy_iv = (cx0_iv, cy0_iv) if d == 0 else (cy0_iv, cx0_iv)
            g_acc = D0
            for a in range(M):
                da = Decimal(a)
                da1 = Decimal(a + 1)
                dxA = iv_sub((da, da), cx_iv)
                dxB = iv_sub((da1, da1), cx_iv)
                u_dist_hi = max(abs(dxA[0]), abs(dxA[1]), abs(dxB[0]), abs(dxB[1]))
                eps_hi = CTX_UP.add(
                    CTX_UP.add(hx0_hi, CTX_UP.multiply(abs_s_hi, hx0_hi)),
                    CTX_UP.multiply(ds_hi, CTX_UP.add(u_dist_hi, hx0_hi)),
                )
                yA = iv_add(cy_iv, iv_mul(s0_iv, dxA))
                yB = iv_add(cy_iv, iv_mul(s0_iv, dxB))
                yL_lo = min(yA[0], yB[0])
                yL_hi = min(yA[1], yB[1])
                yH_hi = max(yA[1], yB[1])

                c0 = max(0, math.floor(CTX_DN.subtract(yL_lo, eps_hi)))
                c1 = min(M - 1, math.floor(CTX_UP.add(yH_hi, eps_hi)))
                if c0 > c1:
                    continue

                any_in = False
                any_straddle = False
                for b in range(c0, c1 + 1):
                    if tmin96_lo[a][b] <= tmax_hi:
                        any_in = True
                        if tmax96_hi[a][b] > tmax_hi:
                            any_straddle = True
                if not any_in:
                    continue

                if not any_straddle:
                    lo0_rd = CTX_DN.subtract(yL_lo, eps_hi)
                    hi0_ru = CTX_UP.add(yL_hi, eps_hi)
                    b_lo = math.floor(lo0_rd)
                    b_hi = math.floor(hi0_ru)
                    t_lo_iv = iv_div_pos(iv_sub((Decimal(b_lo + 1), Decimal(b_lo + 1)), (lo0_rd, lo0_rd)), abs_s_lo, abs_s_hi)
                    t_hi_iv = iv_div_pos(iv_sub((Decimal(b_hi + 1), Decimal(b_hi + 1)), (hi0_ru, hi0_ru)), abs_s_lo, abs_s_hi)
                    t_lo_rd, t_lo_ru = min(D1, max(D0, t_lo_iv[0])), min(D1, max(D0, t_lo_iv[1]))
                    t_hi_rd, t_hi_ru = min(D1, max(D0, t_hi_iv[0])), min(D1, max(D0, t_hi_iv[1]))

                    tau1_lo, tau1_hi = min(t_lo_rd, t_hi_rd), min(t_lo_ru, t_hi_ru)
                    tau2_lo, tau2_hi = max(t_lo_rd, t_hi_rd), max(t_lo_ru, t_hi_ru)
                    if t_lo_ru <= t_hi_rd:
                        m_lo, m_hi = b_lo + 1, b_hi
                    else:
                        m_lo, m_hi = b_lo, b_hi + 1

                    v1 = v2 = v3 = D0
                    if tau1_hi > D0:
                        for b in range(max(0, b_lo), min(M - 1, b_hi) + 1):
                            if tmin96_lo[a][b] <= tmax_hi and rho_dec[a][b] > v1:
                                v1 = rho_dec[a][b]
                    mid_hi = max(D0, CTX_UP.subtract(tau2_hi, tau1_lo))
                    if mid_hi > D0:
                        for b in range(max(0, m_lo), min(M - 1, m_hi) + 1):
                            if tmin96_lo[a][b] <= tmax_hi and rho_dec[a][b] > v2:
                                v2 = rho_dec[a][b]
                    tail_hi = max(D0, CTX_UP.subtract(D1, tau2_lo))
                    if tail_hi > D0:
                        for b in range(max(0, b_lo + 1), min(M - 1, b_hi + 1) + 1):
                            if tmin96_lo[a][b] <= tmax_hi and rho_dec[a][b] > v3:
                                v3 = rho_dec[a][b]
                    col_hi = CTX_UP.add(
                        CTX_UP.add(CTX_UP.multiply(tau1_hi, v1), CTX_UP.multiply(mid_hi, v2)),
                        CTX_UP.multiply(tail_hi, v3),
                    )
                    g_acc = CTX_UP.add(g_acc, col_hi)
                else:
                    sub_acc = D0
                    for j in range(SUB):
                        uL = da + Decimal(j) * inv_sub
                        uR = uL + inv_sub
                        duL = iv_sub((uL, uL), cx_iv)
                        duR = iv_sub((uR, uR), cx_iv)
                        ud_hi = max(abs(duL[0]), abs(duL[1]), abs(duR[0]), abs(duR[1]))
                        eps_s = CTX_UP.add(
                            CTX_UP.add(hx0_hi, CTX_UP.multiply(abs_s_hi, hx0_hi)),
                            CTX_UP.multiply(ds_hi, CTX_UP.add(ud_hi, hx0_hi)),
                        )
                        ysA = iv_add(cy_iv, iv_mul(s0_iv, duL))
                        ysB = iv_add(cy_iv, iv_mul(s0_iv, duR))
                        bf_lo = max(0, math.floor(CTX_DN.multiply(CTX_DN.subtract(min(ysA[0], ysB[0]), eps_s), Decimal(SUB))))
                        bf_hi = min(MF - 1, math.floor(CTX_UP.multiply(CTX_UP.add(max(ysA[1], ysB[1]), eps_s), Decimal(SUB))))
                        if bf_lo > bf_hi:
                            continue
                        af = a * SUB + j
                        vmax_sub = D0
                        for bf in range(bf_lo, bf_hi + 1):
                            bc = bf // SUB
                            vv = rho_dec[a][bc]
                            if vv <= vmax_sub:
                                continue
                            if tmax96_hi[a][bc] <= tmax_hi:
                                vmax_sub = vv
                            elif tmin96_lo[a][bc] <= tmax_hi:
                                key = (af, bf)
                                tmin_sub = tmin1536_cache.get(key)
                                if tmin_sub is None:
                                    an = Decimal(af) + Decimal("0.5")
                                    bn = Decimal(bf) + Decimal("0.5")
                                    x_sub = (CTX_DN.divide(an, dMF), CTX_UP.divide(an, dMF))
                                    y_sub = (CTX_DN.divide(bn, dMF), CTX_UP.divide(bn, dMF))
                                    tmin_sub, _ = eval_T_box_dec_iv(x_sub, y_sub, half_h_sub_hi, half_h_sub_hi)
                                    tmin1536_cache[key] = tmin_sub
                                if tmin_sub <= tmax_hi:
                                    vmax_sub = vv
                        sub_acc = CTX_UP.add(sub_acc, vmax_sub)
                    g_acc = CTX_UP.add(g_acc, CTX_UP.multiply(sub_acc, inv_sub))
            g_hi = CTX_UP.multiply(g_acc, h_up)
            total_sum = CTX_UP.add(total_sum, CTX_UP.multiply(g_hi, g_hi))

    res = CTX_UP.multiply(CTX_UP.multiply(D_COEFF_UP, CTX_UP.multiply(D2, ds_hi)), total_sum)
    assert res >= D0, f"Non-positive upper bound computed: {res}"
    return res


def main():
    parser = argparse.ArgumentParser(description="100% Zero-GPU Independent Python Stdlib CPU Certificate Verifier.")
    parser.add_argument("--cert", type=Path, default=(Path(__file__).resolve().parent / "certificate_continuous_M96_hw_iv_rigorous.json"))
    parser.add_argument("--leaves", type=Path, default=(Path(__file__).resolve().parent / "certificate_leaves_M96_621753.csv.gz"))
    parser.add_argument("--top", type=int, default=3, help="Number of worst leaves to verify in CPU Decimal-IV.")
    parser.add_argument("--sample", type=int, default=9, help="Number of stratified leaves across depths 0..8 to verify.")
    parser.add_argument("--all", action="store_true", help="Exhaustively verify all leaves on CPU.")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Assertions are required")

    t0 = time.time()
    raw = json.loads(args.cert.read_text(encoding="utf-8"))
    rho_int = raw["rho_int"]
    digest = hashlib.sha256(json.dumps(rho_int, separators=(",", ":")).encode("utf-8")).hexdigest()
    assert digest == EXPECTED_RHO_SHA256, f"SHA-256 mismatch: {digest}"
    print(f"[CPU-INDEP] Static rho_int SHA-256 verified: {digest}", flush=True)

    M, SUB, Q_SCALE = 96, 16, 1000
    h_tot, mass, max_B, row_max, dp_max, dm_max = verify_exact_hessian_and_density(rho_int, M, Q_SCALE)
    print(
        f"[CPU-INDEP] Exact Fraction checks PASSED: H={float(h_tot):.4f}<128, "
        f"mass={mass} ({float(mass):.6f}), B={max_B}, row={float(row_max):.5f}, "
        f"+45={float(dp_max):.5f}, -45={float(dm_max):.5f}",
        flush=True,
    )

    # Load all static leaves & verify exact prefix-free disjointness and exact area 1/2 & 1
    leaves = []
    with gzip.open(args.leaves, "rt", encoding="utf-8") as gz:
        header = gz.readline().rstrip("\r\n")
        assert header == "depth,ix,iy,Ks,hw_iv_ub", f"Unexpected header: {header!r}"
        for line_no, raw_line in enumerate(gz, start=2):
            parts = raw_line.rstrip("\r\n").split(",")
            assert len(parts) == 5, f"Malformed CSV row at line {line_no}: {raw_line!r}"
            d_s, ix_s, iy_s, ks_s, ub_s = parts
            depth, ix, iy, Ks = int(d_s), int(ix_s), int(iy_s), int(ks_s)
            assert 0 <= depth < len(EXPECTED_KS), f"Invalid depth={depth} at line {line_no}"
            assert Ks == EXPECTED_KS[depth], f"Unexpected Ks={Ks} for depth={depth} at line {line_no}"
            ub = float(ub_s)
            assert math.isfinite(ub) and 0.0 < ub <= 0.996, f"Invalid gpu_ub={ub_s!r} at line {line_no}"
            leaves.append((depth, ix, iy, Ks, ub))
    assert len(leaves) > 0, "Leaf CSV contains no data rows"

    leaf_set = set()
    area_tri = Fraction(0)
    area_full = Fraction(0)
    n_diag = n_off = 0
    by_depth = {}
    for depth, ix, iy, Ks, ub in leaves:
        N = 16 << depth
        assert 0 <= ix <= iy < N
        key = (depth, ix, iy)
        assert key not in leaf_set
        leaf_set.add(key)
        by_depth.setdefault(depth, []).append((depth, ix, iy, Ks, ub))
        cell_area = Fraction(1, N * N)
        if ix == iy:
            n_diag += 1
            area_tri += cell_area / 2
            area_full += cell_area
        else:
            n_off += 1
            area_tri += cell_area
            area_full += 2 * cell_area
    for depth, ix, iy, _, _ in leaves:
        for d_anc in range(depth):
            assert (d_anc, ix >> (depth - d_anc), iy >> (depth - d_anc)) not in leaf_set
    assert area_tri == Fraction(1, 2) and area_full == Fraction(1, 1)
    print(
        f"[CPU-INDEP] Static partition PASSED: {len(leaves)} leaves (diag={n_diag}, off={n_off}, "
        f"reflected={n_diag + 2*n_off}), prefix_free=TRUE, area_tri={area_tri}, area_full={area_full} "
        f"({time.time() - t0:.2f}s)",
        flush=True,
    )

    # Precompute 96x96 Decimal-IV enclosures on CPU
    rho_dec = [[Decimal(rho_int[a][b]) / Decimal(Q_SCALE) for b in range(M)] for a in range(M)]
    dM = Decimal(M)
    half_h96 = CTX_UP.divide(Decimal("0.5"), dM)
    tmin96_lo = [[D0] * M for _ in range(M)]
    tmax96_hi = [[D0] * M for _ in range(M)]
    for a in range(M):
        an = Decimal(a) + Decimal("0.5")
        x0 = (CTX_DN.divide(an, dM), CTX_UP.divide(an, dM))
        for b in range(M):
            bn = Decimal(b) + Decimal("0.5")
            y0 = (CTX_DN.divide(bn, dM), CTX_UP.divide(bn, dM))
            tmin96_lo[a][b], tmax96_hi[a][b] = eval_T_box_dec_iv(x0, y0, half_h96, half_h96)

    if args.all:
        to_check = leaves
    else:
        to_check = list(leaves[:args.top])
        for d in sorted(by_depth.keys()):
            bucket = by_depth[d]
            pick = bucket[len(bucket) // 2]
            if pick not in to_check:
                to_check.append(pick)
        to_check = to_check[:args.top + args.sample]

    tmin1536_cache = {}
    max_dec_ub = D0
    for idx, (depth, ix, iy, Ks, gpu_ub) in enumerate(to_check):
        t_l = time.time()
        dec_ub = verify_leaf_dec_iv(rho_dec, tmin96_lo, tmax96_hi, tmin1536_cache, M, SUB, depth, ix, iy, Ks)
        if dec_ub > max_dec_ub:
            max_dec_ub = dec_ub
        diff = Decimal(str(gpu_ub)) - dec_ub
        assert dec_ub <= Decimal("0.996"), f"CPU Decimal-IV exceeded 0.996 on {(depth, ix, iy)}: {dec_ub}"
        assert diff >= Decimal("-1e-12"), f"GPU bound failed to dominate CPU Decimal-IV: gpu={gpu_ub}, dec={dec_ub}"
        print(
            f"  [{idx+1}/{len(to_check)}] depth={depth} ({ix},{iy}) Ks={Ks}: "
            f"cpu_dec_iv={float(dec_ub):.9f} <= gpu_hw_iv={gpu_ub:.9f} (diff={float(diff):+.2e}) "
            f"[{time.time()-t_l:.2f}s]",
            flush=True,
        )

    print(
        f"[CPU-INDEP COMPLETE] All {len(to_check)} checked leaves PASSED <= 0.996 "
        f"(max_cpu_dec_iv={float(max_dec_ub):.9f}, total {time.time()-t0:.2f}s)",
        flush=True,
    )


if __name__ == "__main__":
    main()

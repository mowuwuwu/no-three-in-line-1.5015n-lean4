# Breaking the $\frac{3}{2}n$ Barrier in the No-Three-in-Line Problem via a Concave L-Wavefront Compensated Weighted Rödl Nibble

> **Research draft.** The numerical premise below is external. The [Lean theorem](lean/Conditional.lean) proves the implication from that premise. See the [verification boundary](README.md) before interpreting the result.

**Main theorem under the external estimate (E) in §1.3.** *There exists an absolute constant $N_0 \in \mathbb{N}$ such that for every integer $n \ge N_0$, there exists a subset $S \subseteq \{0, 1, \dots, n-1\}^2$ containing no three collinear points with*
$$
|S| \ge 1.5015 \, n = \frac{3003}{2000} n > \frac{3}{2} n.
$$

Under (E), this strictly improves the Hall–Jackson–Sudbery–Wild (1975) lower bound $t(n) \ge (\frac{3}{2} - o(1)) n$. Unlike the HJSW construction—which relies on a deterministic modular hyperbola over $\mathbb{F}_p$—our construction is **purely probabilistic** ($\rho_0 \equiv 0$, no algebraic base, no primality restriction on $n$) and applies uniformly to every sufficiently large integer $n$.

---

## Architecture of the Proof

The argument has four parts. Only the fixed-time numerical estimate in Part I is supplied externally to the Lean theorem.

1. **Numerical certificate.** A symmetric polynomial of degree six orders a rational piecewise-constant density on a $96\times96$ grid. Its mass is $144193/96000$. Each closed dyadic leaf requires a bound on both charts at a common upper time.
2. **Part II (Number-Theoretic & Arithmetic-Geometric Lattice Lemmas)**:
   - Elementary Euler-totient reciprocal sum and coprime slope equidistribution stated for **bounded total variation** functions $F$ (uniform across all base points $(x, y) \in [0, 1]^2$, avoiding boundary Lipschitz blow-up).
   - Two elementary arithmetic-geometric lattice lemmas (**Point-Line Hitting Set Lemma** and **Universal Pairwise Codegree Sum Lemma**) showing that for any $w \notin L$, $|H(w, L)| = O(n \tau_{\max}(2n^2) \log n) \le n^{1+o(1)}$, and for any distinct $x_1, x_2 \in G_n$, $\sum_{z \notin L(x_1, x_2)} \frac{1}{a(x_1, z) a(x_2, z)} = O((\log n)^2 \tau_{\max}(2n^2)) = n^{o(1)}$.
3. **Part III (Raw-Open Decoupled Compensated Rödl Nibble & Product-Harmonic Weights)**:
   - A multi-round vertex-weighted Rödl nibble with $R = \Theta_{K, B}(n^{\eta/5})$ rounds ($\eta = 0.004$, step size $\Delta \rho_q \in [\frac{1}{2} n^{-\eta/5}, n^{-\eta/5}]$) and sampling probabilities $p_q(w) = \min\big(1, \frac{\Delta \rho_q}{n Z_{q-1}(w)}\big)$.
   - **Raw-Open Decoupling**: The filtration dynamics $(W_{\le q}, O_q, Z_q)$ evolve purely from the independent Bernoulli draws $W_q \subseteq O_{q-1} \cap R_{(q)}$ (with $O_q := \{v \in G_n \setminus W_{\le q} : \forall L \ni v,\ |L \cap W_{\le q}| \le 1\}$), while conflict deletion $W'_q \subseteq W_q$ is applied *only* to form the final collinear-triple-free output set $S_R := \bigcup_{q=1}^R W'_q \subseteq W_{\le R}$. This completely eliminates conflict-deletion correlations from every martingale and supermartingale in Parts III–IV.
   - **Constant Compensator Cutoff $A_0 = \lceil 10^5 B / \eta^2 \rceil = O(1)$**: $Z_q(v)$ uses the deterministic 3-state survival product $\prod_{1 \le a(L) \le A_0} \psi(L, q)$ over the $O(A_0^2) = O(1)$ short lines, and the **exact** $\mathcal{F}_{q-1}$-measurable conditional survival product over all active lines with $a(L) > A_0$. Consequently:
     1. The product-harmonic martingale weight $\Phi_{q^*}(v; q) = \prod_{1 \le a(L) \le A_0} \tilde{h}_L(|(L \setminus \{v\}) \cap W_{\le q}|, q; q^*)$ is **deterministically** bounded in $[C_\Phi^{-1}, C_\Phi]$ on $O_q$ (no high-probability (G5) invariant needed!).
     2. For a single open vertex the active long-line factors cancel. For pairs we also estimate shared blockers. The clock $\Lambda_q$ limits drift amplification to a constant independent of $n$.
4. **Part IV (Self-Contained Variance-Weighted TBDI, Exact Supermartingale Upper-Dominance, & Inductive Closure)**:
   - **Lemma 4.0 (Self-Contained Variance-Weighted Typical Bounded Differences)** proved directly from Lipschitz extension on a decreasing good event $\Gamma$, Doob's maximal inequality, and standard Freedman's inequality (with deterministic jump and variance bounds).
   - **Lemma 4.1** bounds joint sampling and survival probabilities by comparing normalized weights across successive rounds and charging repeated blocking coordinates to an overlap term.
   - Joint inductive closure of the four invariants **(G1)–(G4)** using strictly off-diagonal discrete targets $\widehat{\mathcal{Q}}^{\text{disc}}_{> a_*}$ and $\widehat{D}^{\text{disc}}_{> a_*}$ and a one-sided lower bound $Z_q(v) \ge n^{-\alpha_{\rho(t^{(q)})}(v/n) - \eta/10}$ on active/future rectangles, proving $\Pr(\tau \le R) = o(1)$ and hence $|S_R| = (1 - o(1)) I[\rho^*] n \ge 1.5015 n$ w.h.p.

---

## Part I — Continuous Radon Functional & Rigorous Certificate

### 1.1 Definitions

For any bounded Borel measurable density $\rho : [0, 1]^2 \to [0, \infty)$ and $(x, y) \in [0, 1]^2$, define the chord integrals for slope $s \in [-1, 1]$:
$$
g_\rho(x, y; s) := \int_{L_s(x, y)} \rho\big(u,\, y + s(u - x)\big)\,du, \qquad \tilde{g}_\rho(x, y; s) := \int_{\tilde{L}_s(x, y)} \rho\big(x + s(v - y),\, v\big)\,dv,
$$
where $L_s(x, y) = \{u \in [0, 1] : y + s(u - x) \in [0, 1]\}$ and $\tilde{L}_s(x, y) = \{v \in [0, 1] : x + s(v - y) \in [0, 1]\}$. Define the **Radon squared-chord blocking exponent**:
$$
\alpha_\rho(x, y) := \frac{3}{\pi^2}\left[\int_{-1}^{1} g_\rho(x, y; s)^2\,ds + \int_{-1}^{1} \tilde{g}_\rho(x, y; s)^2\,ds\right].
$$
Clearly $\alpha_\rho$ is **monotone** in $\rho$: if $0 \le \rho_1 \le \rho_2$ pointwise on $[0, 1]^2$, then $\alpha_{\rho_1}(x, y) \le \alpha_{\rho_2}(x, y)$ everywhere.

For any primitive direction $d = (a, b) \in \mathbb{Z}^2$ ($\gcd(a, b) = 1$, $a \ge 1$ or $(a, b) = (0, 1)$), let $a_{\max}(d) := \max(|a|, |b|)$. For any line $L \subset \mathbb{R}^2$ parallel to $d$, define its **normalized line load**:
$$
\mu_\rho(L) := \frac{1}{a_{\max}(d)} \int_{L \cap [0, 1]^2} \rho\,d\ell_\infty,
$$
where $d\ell_\infty$ denotes $du$ if $|a| \ge |b|$ and $dv$ if $|b| > |a|$.

### 1.2 Explicit Concave L-Wavefront Pair $(\rho^*, T)$

Define the $x \leftrightarrow y$-symmetric **degree-6** wavefront arrival-time polynomial $T : [0, 1]^2 \to \mathbb{R}$ in coordinates $S = x + y - 1 \in [-1, 1]$ and $D = x - y \in [-1, 1]$:
$$
T(x, y) := \sum_{k=1}^{14} w_k S^{p_k} D^{q_k},
$$
with exact rational coefficients $w_k = W_{P, k} / 10^4$ (`W_P_NUM` in [certify_continuous_gpu_fp64_rigorous.py](numerics/certify_continuous_gpu_fp64_rigorous.py)):

| $(p, q)$ | $(0,0)$ | $(1,0)$ | $(0,2)$ | $(2,0)$ | $(1,2)$ | $(0,4)$ | $(3,0)$ | $(2,2)$ | $(1,4)$ | $(4,0)$ | $(0,6)$ | $(2,4)$ | $(3,2)$ | $(5,0)$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $10^4 w$ | `9131` | `17053` | `-6290` | `-757` | `-11333` | `3226` | `646` | `-4592` | `-6003` | `4163` | `-321` | `8028` | `-7833` | `2929` |

*(The highest-degree monomials are $D^6$ and $S^2 D^4$, both of total degree $6$; because $q_k$ is even for every term, $T(y, x) = T(x, y)$ identically.)*

**Lemma 1.1 (Global Second-Order Taylor Bound on $T$).** *For all $(x, y) \in [0, 1]^2$, the partial derivatives of $T$ satisfy the exact rational bounds*
$$
|T_{SS}| \le \frac{46541}{2500} = 18.6164, \qquad |T_{SD}| \le \frac{44067}{2500} = 17.6268, \qquad |T_{DD}| \le \frac{27681}{1000} = 27.6810,
$$
*whence*
$$
\tfrac12\big(\|T_{xx}\|_\infty+2\|T_{xy}\|_\infty+\|T_{yy}\|_\infty\big)\le 2\big(\|T_{SS}\|_\infty+\|T_{SD}\|_\infty+\|T_{DD}\|_\infty\big)\le 319621/2500<128.
$$
*Consequently, on any closed rectangle $Q = [x_0 - \delta_x, x_0 + \delta_x] \times [y_0 - \delta_y, y_0 + \delta_y] \subseteq [0, 1]^2$,*
$$
\forall (x, y) \in Q,\quad \big|T(x, y) - T(x_0, y_0)\big| \le |T_x(x_0, y_0)|\delta_x + |T_y(x_0, y_0)|\delta_y + 128 \max(\delta_x, \delta_y)^2.
$$
*Proof.* Using $\partial_x = \partial_S + \partial_D$, $\partial_y = \partial_S - \partial_D$, $T_{xx} = T_{SS} + 2 T_{SD} + T_{DD}$, $T_{yy} = T_{SS} - 2 T_{SD} + T_{DD}$, $T_{xy} = T_{SS} - T_{DD}$, and $|S|, |D| \le 1$ on $[0, 1]^2$, direct exact rational summation over the 14 monomials gives $\sum_{p \ge 2} |w_k| p(p-1) = 18.6164$, $\sum_{p, q \ge 1} |w_k| pq = 17.6268$, and $\sum_{q \ge 2} |w_k| q(q-1) = 27.6810$. By the triangle inequality, $\frac{1}{2}(|T_{xx}| + 2|T_{xy}| + |T_{yy}|) \le 2(\max|T_{SS}| + \max|T_{SD}| + \max|T_{DD}|) \le 127.8484 < 128$. Taylor's theorem with Lagrange remainder completes the proof. $\square$

Next, let $\rho^* : [0, 1]^2 \to [0, 2.918]$ be the explicit symmetric piecewise-constant rational density on the $M \times M$ grid ($M = 96$, quantized to multiples of $10^{-3}$) stored in [certificate_continuous_M96_hw_iv_rigorous.json](numerics/certificate_continuous_M96_hw_iv_rigorous.json). Use half-open cells and set the density to zero on $x=1$ or $y=1$ and outside the square. Define the wavefront family by
$$
\rho^*_t(x, y) := \rho^*(x, y) \cdot \mathbf{1}_{T(x, y) \le t} \qquad (t \in \mathbb{R}).
$$

### 1.3 Rigorous Computer-Assisted Certification Theorem

**Theorem 1.2 (Continuous wavefront certificate).** *The explicit rational pair $(\rho^*, T)$ above satisfies the following properties, with (4) conditional on the external estimate below:*
1. *(Total Mass)* Exact rational integral:
   $$
   I[\rho^*] = \iint_{[0, 1]^2} \rho^*(x, y)\,dx\,dy = \frac{144193}{96000} = 1.50201041\overline{6} > \frac{3}{2} + 0.002.
   $$
2. *(Uniform Boundedness)* $0 \le \rho^*(x, y) \le B := \frac{1459}{500} = 2.918$ everywhere on $[0, 1]^2$.
3. *(Strict Sub-Saturation of All Short-Step Lines)* For **every** primitive direction $d = (a, b)$ and **every** line $L \subset \mathbb{R}^2$ parallel to $d$,
   $$
   \mu_{\rho^*}(L) \le \frac{190037}{96000} = 1.979552\dots < 2 - 0.02.
   $$
   Specifically:
   - Horizontal rows & vertical columns: exact maximum $\frac{190037}{96000} \approx 1.97955$;
   - $+45^\circ$ diagonals ($y - x = c$): exact maximum $\frac{109612}{96000} \approx 1.14179$;
   - $-45^\circ$ diagonals ($x + y = c$): exact maximum $\frac{166770}{96000} \approx 1.73719$;
   - Every line with $a_{\max}(d) \ge 2$: $\mu_{\rho^*}(L) \le \frac{B}{a_{\max}(d)} \le \frac{2.918}{2} = 1.459 < 1.98$.
4. For every $(x,y)\in[0,1]^2$,
   $$
   \alpha_{\rho^*_{T(x,y)}}(x,y)\le 249/250.
   $$

**External numerical premise (E).** For a closed source leaf $Q$ with center $(x_0,y_0)$ and half-widths $h_x,h_y$, define the rational time
$$
U_Q=T(x_0,y_0)+|T_x(x_0,y_0)|h_x+|T_y(x_0,y_0)|h_y+128\max(h_x,h_y)^2.
$$
Write $t_{\max}(Q)=U_Q$ throughout the schedule. The required estimate is
$$
\tag{E}\sup_{(x,y)\in Q}\alpha_{\rho^*_{U_Q}}(x,y)\le 249/250\qquad\text{for every source leaf }Q.
$$
This is the meaning of the Lean hypothesis **SourceWavefrontBounds**. In grid units the horizontal chord integrates the integer density on $[0,96)$ at center $(96x,96y)$ and divides by $96000$. Symmetry gives the other chart by exchanging coordinates. The Lean theorem takes (E) explicitly. The external computation and its rounding guarantees are separate from the formal implication.

*Proof and numerical method.*
- Properties (1)–(3) are exact finite `fractions.Fraction` sums over the $96 \times 96$ integer table `rho_int`. For $\pm 45^\circ$ diagonals, since $\rho^*$ is constant on $[a/M, (a+1)/M) \times [b/M, (b+1)/M)$, every chord integral $\int_{y = \pm x + c} \rho^*\,du$ is a convex combination of two consecutive discrete diagonal sums, so its supremum over all $c \in \mathbb{R}$ equals the maximum discrete diagonal sum divided by $1000 M$.
- The upper-triangle source list consists of 621,753 dyadic squares including 572 diagonal squares. Reflect the off-diagonal squares and keep each diagonal square once. On the finest $4096\times4096$ grid the half-open squares cover every cell exactly once. Their closures cover the closed unit square. Symmetry of $T$ and $\rho^*$ gives (E) for each reflection. For every point in the closure of a leaf, Lemma 1.1 gives $T(x,y)\le U_Q$. Monotonicity then proves (4) from (E). $\square$

**How the external computation bounds (E).** The archived verifier uses the following enclosures.

1. The FP64 upper endpoint $\widehat U_Q$ encloses $U_Q$ from above. At fixed time $\widehat U_Q$, discard a density cell only when its lower time bound exceeds $\widehat U_Q$. Retain its density if its upper time bound is at most $\widehat U_Q$. For a straddling cell either retain the whole cell or apply the lower-bound test on each of $16\times16$ subcells. All these choices dominate $\rho^*_{U_Q}$ since every point with $T\le U_Q$ survives each applicable test.
2. In grid units consider a column $[a,a+1]$, center $(c_x,c_y)$ with radii $(r_x,r_y)$, and a slope bin centered at $s_0=-1+(2k+1)/K_s$ with half-width $\Delta s=1/K_s$. At abscissa $u$ the displacement from $c_y+s_0(u-c_x)$ is at most
   $$
   r_y+|s_0|r_x+\Delta s\big(\max_{u\in[a,a+1]}|u-c_x|+r_x\big).
   $$
   This follows by expanding the line at the perturbed center and slope. The estimate also holds on a subcolumn with its own maximum.
3. Parameterize the column from the lower to the higher center-line ordinate. Each edge of the resulting tube rises by $|s_0|<1$, crossing at most one integer level in the interior. Compute intervals for the two crossing times, clipped to $[0,1]$. Before the first crossing the initial range of rows applies. After the last, both indices have advanced by one. If the order is uncertain, use the union of the two possible middle ranges. For each piece multiply an upper bound for its length by the greatest retained density of any candidate row. A refined column instead uses the maximum over all reachable fine rows in each subcolumn times its width. Rows outside the grid contribute zero.
4. Sum the column bounds, divide by 96, square, and sum over both charts and all bins with weight $(303963551/10^9)(2/K_s)$. This coefficient bounds the exact quadrature factor from above because $3/\pi^2<303963551/10^9$. The computation uses directed rounding for the enclosures and upper sums. Its reported maximum and the limits of independent checking are given in the appendix.

### 1.4 Finite Piecewise-Constant Schedule Extraction

**Corollary 1.3 (Finite Certified Rectangular Schedule).** *Form the symmetric partition of $[0, 1)^2$ from the verified upper-triangle dyadic leaves $\{Q_1, \dots, Q_L\}$ by keeping each diagonal leaf ($x_l = y_l, x_h = y_h$) **once** and reflecting each off-diagonal leaf ($x_l < y_l$) across $x = y$, taking every box to be half-open $[x_l, x_h) \times [y_l, y_h)$. Intersect each resulting half-open dyadic square with the $96 \times 96$ half-open grid cells $[a/96, (a+1)/96) \times [b/96, (b+1)/96)$ (splitting each square into at most $36$ axis-aligned half-open rectangles on which $\rho^*$ is constant: $36$ at depth $0$, $9$ at depth $1$, and at most $4$ at depths $\ge 2$), and order the resulting finite partition $\{R_1, \dots, R_K\}$ of $[0, 1)^2$ in non-decreasing order of the parent leaf bound $t_{\max}(Q_{j(s)})$:*
$$
t_{\max}(Q_{j(1)}) \le t_{\max}(Q_{j(2)}) \le \dots \le t_{\max}(Q_{j(K)}).
$$
*Define the cumulative piecewise-constant density $\rho_s(u, v) := \sum_{r=1}^s \Delta_r \mathbf{1}_{R_r}(u, v)$ where $\Delta_r := \rho^*|_{R_r} \in [0, 2.918]$. Set $\eta := 0.004$. Then:*
1. $\{R_1, \dots, R_K\}$ is a pairwise-disjoint partition of $[0, 1)^2$, so every lattice point $v \in G_n = \{0, \dots, n-1\}^2$ satisfies $v/n \in R_{s(v)}$ for a **unique** stage index $s(v) \in \{1, \dots, K\}$.
2. $\rho_K \equiv \rho^*$ on $[0, 1)^2$, so $I[\rho_K] = \sum_{s=1}^K \Delta_s \operatorname{Area}(R_s) = \frac{144193}{96000} = 1.5020104\dots > 1.502$.
3. $\sup_L \mu_{\rho_K}(L) \le \frac{190037}{96000} < 1.98 < 2 - \eta$.
4. *For every $s \in \{1, \dots, K\}$ and every $r \in \{s, \dots, K\}$ (i.e., every active or future rectangle at stage $s$),*
   $$
   \sup_{(x, y) \in \overline{R_r}} \alpha_{\rho_s}(x, y) \le \sup_{(x, y) \in \overline{R_r}} \alpha_{\rho_r}(x, y) \le 0.996 = 1 - \eta.
   $$

*Proof.* Disjointness and exact coverage of $[0, 1)^2$ follow from the prefix-free exact-area verification in Theorem 1.2 (counting diagonal squares once). For any $r \in \{1, \dots, K\}$ and any $r' \le r$, every $(u, v) \in R_{r'} \subseteq Q_{j(r')}$ satisfies $T(u, v) \le t_{\max}(Q_{j(r')}) \le t_{\max}(Q_{j(r)})$, so $\rho_r \le \rho^*_{t_{\max}(Q_{j(r)})}$ pointwise. By monotonicity of $\alpha$ and (E), $\sup_{(x,y)\in\overline{R_r}} \alpha_{\rho_s}(x,y) \le \sup_{(x,y)\in\overline{R_r}} \alpha_{\rho_r}(x,y) \le \sup_{(x,y)\in\overline{Q_{j(r)}}} \alpha_{\rho^*_{t_{\max}(Q_{j(r)})}}(x,y) \le 0.996$ for all $s \le r$. $\square$

---

## Part II — Number-Theoretic & Arithmetic-Geometric Lattice Lemmas

Let $G_n := \{0, 1, \dots, n-1\}^2$. For any two distinct lattice points $u, v \in G_n$, let $L(u, v)$ denote the unique affine line through $u$ and $v$, let $g(u, v) := \gcd(|u_x - v_x|, |u_y - v_y|)$, and define the **primitive step size**
$$
a(u, v) := \frac{\|u - v\|_\infty}{g(u, v)} \in \{1, 2, \dots, n-1\}.
$$
For the discrete sums in Parts II–IV take only lattice lines meeting $G_n$ with primitive direction $d$ as in §1.1 and $1\le a(L)=\|d\|_\infty\le n$. This includes every line through two distinct grid points. Singleton lines in this finite family are retained in the direction sums. In particular
$$
|L\cap G_n|\le\lfloor(n-1)/a(L)\rfloor+1\le 2n/a(L).
$$
There are $4\varphi(a)$ directions at step $a$. Each grid point and direction determine a line. There are $n^2$ points and $O(n^2)$ directions, hence $O(n^4)$ lines. Write $R_s\cap G_n=\{v\in G_n:v/n\in R_s\}$ and use the same scaling when comparing a lattice line with a continuous chord.

### 2.1 Discrete-to-Continuous Radon Bridge (Uniform Bounded Total Variation)

**Lemma 2.1 (Euler Totient Reciprocal Sum).** *For every integer $m \ge 1$,*
$$
\sum_{a=1}^{m} \frac{\varphi(a)}{a^2} = \frac{6}{\pi^2} \log m + O(1).
$$
*Proof.* Using Möbius inversion $\varphi(a) = \sum_{d \mid a} \mu(d)(a/d)$ and writing $a = dk$,
$$
\sum_{a=1}^{m} \frac{\varphi(a)}{a^2} = \sum_{d=1}^{m} \frac{\mu(d)}{d^2} H_{\lfloor m/d \rfloor} = \sum_{d=1}^{m} \frac{\mu(d)}{d^2} \Big(\log m - \log d + O(1)\Big) = \frac{6}{\pi^2}\log m + O(1),
$$
since $\sum_{d=1}^\infty \mu(d)/d^2 = 1/\zeta(2) = 6/\pi^2$ and $\sum_{d=1}^\infty (\log d)/d^2 < \infty$. *(Machine-checked in Lean 4 in `EulerTotientAsymptotic.lean` and `MoebiusInvSqSixOverPiSq.lean`.)* $\square$

**Lemma 2.2 (Coprime Slope Equidistribution for Bounded Total Variation).** *Let $F : [-1, 1] \to [0, M]$ have finite total variation $V(F) := \sup_{-1 = s_0 < \dots < s_r = 1} \sum_{i=1}^r |F(s_i) - F(s_{i-1})| < \infty$. Then for all integers $1 \le A < m$,*
$$
\sum_{a=A+1}^{m} \frac{1}{2 a^2} \sum_{\substack{-a < b \le a \\ \gcd(a,b)=1}} F(b/a) = \frac{3}{\pi^2}\left(\log\frac{m}{A}\right) \int_{-1}^{1} F(s)\,ds + O\big(M + V(F)\big),
$$
*where the implied constant is absolute (independent of $A, m, M, V(F)$).*

*Proof.* Insert $\mathbf{1}_{\gcd(a, b)=1} = \sum_{d \mid \gcd(a, b)} \mu(d)$ and set $a = dk, b = d\ell$:
$$
\sum_{a=A+1}^{m} \frac{1}{2a^2} \sum_{\substack{-a<b\le a \\ \gcd(a,b)=1}} F(b/a) = \sum_{d=1}^{m} \frac{\mu(d)}{2 d^2} \sum_{k = \lfloor A/d \rfloor + 1}^{\lfloor m/d \rfloor} \frac{1}{k} \left(\frac{1}{k}\sum_{\ell = -k + 1}^{k} F(\ell/k)\right).
$$
For any integer $k \ge 1$, partitioning $[-1, 1]$ into the $2k$ subintervals $I_\ell = [(\ell-1)/k, \ell/k]$ ($\ell = -k+1, \dots, k$), each subinterval satisfies $\left|\frac{1}{k} F(\ell/k) - \int_{I_\ell} F(s)\,ds\right| \le \frac{1}{k} \operatorname{osc}_{I_\ell}(F)$. Summing over $\ell = -k+1, \dots, k$ gives the uniform Riemann-sum bound
$$
\left|\frac{1}{k}\sum_{\ell = -k+1}^{k} F(\ell/k) - \int_{-1}^{1} F(s)\,ds\right| \le \frac{V(F)}{k}.
$$
Consequently:
- The error summed over $d, k$ is bounded by $\sum_{d=1}^m \frac{1}{2 d^2} \sum_{k=1}^{\infty} \frac{V(F)}{k^2} \le \frac{\pi^4}{72} V(F) = O(V(F))$.
- The main term is $\frac{1}{2}\big(\int_{-1}^1 F\big) \sum_{d=1}^m \frac{\mu(d)}{d^2} (H_{\lfloor m/d \rfloor} - H_{\lfloor A/d \rfloor})$. Using $H_x = \log x + \gamma + O(1/x)$ for $x \ge 1$ and $H_0 = 0$, we have $H_{\lfloor m/d \rfloor} - H_{\lfloor A/d \rfloor} = \log(m/A) + O(1)$ for $1 \le d \le A$, and $H_{\lfloor m/d \rfloor} - H_{\lfloor A/d \rfloor} = \log(m/A) - \log(d/A) + O(1)$ for $A < d \le m$. Summing over $d = 1, \dots, m$:
  $$
  \sum_{d=1}^m \frac{\mu(d)}{d^2} \big(H_{\lfloor m/d \rfloor} - H_{\lfloor A/d \rfloor}\big) = \left(\log\frac{m}{A}\right) \sum_{d=1}^m \frac{\mu(d)}{d^2} - \sum_{d=A+1}^m \frac{\mu(d) \log(d/A)}{d^2} + O(1) = \frac{6}{\pi^2} \log\frac{m}{A} + O(1),
  $$
  since $\sum_{d > m} \frac{\log m}{d^2} = O(\frac{\log m}{m}) = O(1)$ and, as $t \mapsto \frac{\log(t/A)}{t^2}$ is unimodal on $[A, \infty)$ with maximum $\frac{1}{2e A^2}$, $\sum_{d > A} \frac{\log(d/A)}{d^2} \le \frac{1}{A} \int_1^\infty \frac{\log u}{u^2}\,du + \frac{1}{2e A^2} = \frac{1}{A} + \frac{1}{2e A^2} = O(1)$.
Multiplying by $\frac{1}{2} \int_{-1}^1 F(s)\,ds \le M$ yields the stated bound with an absolute implied constant. $\square$

**Corollary 2.2a (Uniform Total Variation of Piecewise-Constant Radon Chords).** *For any piecewise-constant density $\rho = \sum_{r=1}^K c_r \mathbf{1}_{R_r}$ on $K$ pairwise disjoint axis-aligned Borel rectangles $R_r \subseteq [0, 1]^2$ with $0 \le c_r \le B$, and **every** base point $(x, y) \in [0, 1]^2$, the functions $F_1(s) := g_\rho(x, y; s)^2$ and $F_2(s) := \tilde{g}_\rho(x, y; s)^2$ satisfy $0 \le F_i(s) \le B^2$ and*
$$
V(F_1),\ V(F_2) \le 40 K B^2,
$$
*uniformly in $(x, y) \in [0, 1]^2$.*

*Proof.* For each fixed $u$ the set of slopes with $(u,y+s(u-x))\in R$ is an interval, possibly empty, a singleton, or the full slope range. Its indicator has total variation at most two, including all endpoint jumps. For any finite slope partition bring the sum of absolute chord increments inside the integral by the triangle inequality. Integration over $0\le u\le1$ bounds each rectangle's chord variation by two. Thus $V(g_\rho)\le2KB$. Disjointness gives $\|g_\rho\|_\infty\le B$, so $V(g_\rho^2)\le4KB^2$. Exchange coordinates for the other chart. $\square$

### 2.2 Arithmetic-Geometric Lattice Lemmas

Let $\tau(d) := \sum_{g \mid d} 1$ be the divisor function, and recall $\tau_{\max}(N) := \max_{1 \le d \le N} \tau(d) = \exp\big((1 + o(1))\frac{\log 2 \cdot \log N}{\log\log N}\big) = N^{o(1)}$.

**Lemma 2.3 (Point-Line Hitting Set Lemma).** *Fix any primitive lattice line $L$ of direction $\mathbf{v}_L = (a_1, b_1)$ (swap coordinates and reverse orientation if necessary so $a_1=a(L)\ge1$) and any lattice point $w \in G_n \setminus L$. Define the hitting set*
$$
H(w, L) := \big\{x \in G_n \setminus \{w\} : L(w, x) \cap (L \cap G_n) \ne \emptyset\big\}.
$$
*Then:*
1. $\displaystyle \sum_{z \in L \cap G_n} \frac{1}{a(w, z)} \le \tau_{\max}(2n^2) \left(1 + \frac{5 + 4 \log n}{a_1}\right) = O\big(\tau_{\max}(2n^2) \log n\big) = n^{o(1)}.$
2. $\displaystyle \sum_{\substack{z \in L \cap G_n \\ a(w, z) \ge a_1}} \frac{1}{a(w, z)} \le \tau_{\max}(2n^2) \cdot \frac{6 + 4 \log n}{a_1}.$
3. $\displaystyle |H(w, L)| \le 2 n \cdot \tau_{\max}(2n^2) \left(1 + \frac{6 + 4 \log n}{a_1}\right) = O\big(n \cdot \tau_{\max}(2n^2) \log n\big) \le n^{1 + o(1)}.$

*Proof.* If $|L \cap G_n| = 0$, all three sums vanish. If $|L \cap G_n| = 1$, say $L \cap G_n = \{z_0\}$, then (1) is $\frac{1}{a(w, z_0)} \le 1$, (2) is either $0$ or $\frac{1}{a(w, z_0)} \le \frac{1}{a_1}$, and (3) is $|L(w, z_0) \cap G_n| \le \frac{2n}{a(w, z_0)} \le 2n$; all three inequalities hold trivially.

Assume now $|L \cap G_n| \ge 2$. Then two distinct points of $L \cap G_n$ differ by a nonzero integer multiple of $\mathbf{v}_L$, forcing $a_1 = \|\mathbf{v}_L\|_\infty \le n - 1$. Pick any $p_0 \in L \cap G_n$ and set $d := |\det(\mathbf{v}_L, w - p_0)|$. Because $w \notin L$, $1 \le d \le 2 a_1 n \le 2 n^2$, so $\tau(d) \le \tau_{\max}(2n^2)$.

Parameterize $L \cap \mathbb{Z}^2 = \{p_0 + k \mathbf{v}_L : k \in \mathbb{Z}\}$. For any $z = p_0 + k \mathbf{v}_L \in L \cap G_n$, let $g_z := \gcd(|z_x - w_x|, |z_y - w_y|)$. Since $g_z$ divides both coordinates of $z - w$, it divides $\det(\mathbf{v}_L, z - w) = \det(\mathbf{v}_L, p_0 - w) = \pm d \ne 0$, so $g_z \mid d$.

Fix a divisor $g \mid d$, and consider all $z = p_0 + k \mathbf{v}_L \in L \cap G_n$ with $g_z = g$. For any two such points $z = p_0 + k \mathbf{v}_L$ and $z' = p_0 + k' \mathbf{v}_L$, we have $g \mid (z - z') = (k - k')\mathbf{v}_L$; since $\gcd(a_1, b_1) = 1$, this forces $g \mid (k - k')$. Thus consecutive indices $k$ with $g_z = g$ differ by at least $g$, so along the dominant coordinate of $\mathbf{v}_L$ (of magnitude $a_1$), consecutive points are spaced by at least $g a_1$.

Let $z^{(0)}$ minimize $\|z - w\|_\infty$ among all $z \in L \cap G_n$ with $g_z = g$. For the $j$-th point $z^{(\pm j)}$ on either side of $z^{(0)}$ ($j \ge 1$), we have $\|z^{(\pm j)} - w\|_\infty \ge \frac{1}{2} j g a_1$, and therefore
$$
a\big(w, z^{(\pm j)}\big) = \frac{\|z^{(\pm j)} - w\|_\infty}{g} \ge \frac{1}{2} j a_1.
$$
Summing over all $z \in L \cap G_n$ with $g_z = g$:
- For (1): $a(w, z^{(0)}) \ge 1$, giving $\le 1 + 2 \sum_{j=1}^n \frac{2}{a_1 j} \le 1 + \frac{4(1 + \log n)}{a_1} \le 1 + \frac{5 + 4\log n}{a_1}$. Summing over all $g \mid d$ gives (1).
- For (2): restricting to $a(w, z) \ge a_1$ replaces the leading $1$ by $\frac{1}{a_1}$, giving $\le \frac{1}{a_1} + \frac{4(1 + \log n)}{a_1} \le \frac{6 + 4\log n}{a_1}$. Summing over $g \mid d$ gives (2).
- For (3): every $x \in H(w, L)$ lies on $L(w, z)$ for some $z \in L \cap G_n$, and $|L(w, z) \cap G_n| \le \frac{2n}{a(w, z)}$, so $|H(w, L)| \le 2n \sum_{z \in L \cap G_n} \frac{1}{a(w, z)}$, yielding (3) by (1). $\square$

**Lemma 2.4 (Universal Pairwise Codegree Sum Lemma).** *For any two distinct lattice points $x_1, x_2 \in G_n$,*
$$
\sum_{z \in G_n \setminus L(x_1, x_2)} \frac{1}{a(x_1, z) \cdot a(x_2, z)} \le C_0 (\log n)^2 \cdot \tau_{\max}(2n^2) = n^{o(1)},
$$
*for an absolute constant $C_0 > 0$.*

*Proof.* Split $z \in G_n \setminus L(x_1, x_2)$ into $a(x_1, z) \le a(x_2, z)$ and $a(x_2, z) < a(x_1, z)$; by symmetry it suffices to bound the first sum. Group $z$ by the unique primitive line $L_1 = L(x_1, z)$ through $x_1$, which has step $a_1 = a(L_1) \in \{1, \dots, n-1\}$ and satisfies $x_2 \notin L_1$ (since $z \notin L(x_1, x_2)$). Applying Lemma 2.3(2) to $(x_2, L_1)$:
$$
\sum_{\substack{z \in G_n \setminus L(x_1, x_2) \\ a(x_1, z) \le a(x_2, z)}} \frac{1}{a(x_1, z) a(x_2, z)} = \sum_{\substack{L_1 \ni x_1 \\ L_1 \not\ni x_2}} \frac{1}{a(L_1)} \sum_{\substack{z \in (L_1 \cap G_n)\setminus\{x_1\} \\ a(x_2, z) \ge a(L_1)}} \frac{1}{a(x_2, z)} \le \sum_{a_1 = 1}^{n} \frac{4 \varphi(a_1)}{a_1} \cdot \tau_{\max}(2n^2) \frac{6 + 4\log n}{a_1}.
$$
By Lemma 2.1, $\sum_{a_1=1}^n \frac{\varphi(a_1)}{a_1^2} = O(\log n)$, yielding $O((\log n)^2 \tau_{\max}(2n^2))$. $\square$

---

## Part III — Raw-Open Compensated Rödl Nibble and Product-Harmonic Weights

Fix the certified finite rectangular schedule $(R_s, \Delta_s)_{s=1}^K$ from Corollary 1.3, with constants $B = 2.918$, $\eta = 0.004$, $I[\rho_K] = \frac{144193}{96000} > 1.502$, $\sup_L \mu_{\rho_K}(L) \le 1.98 < 2 - \eta$, and $\sup_{(x,y)\in\overline{R_r}} \alpha_{\rho_s}(x, y) \le 1 - \eta$ for all $1 \le s \le r \le K$.

### 3.1 Parameters, Nibble Rounds, & Discrete Short-Line 3-State ODE

For sufficiently large $n \ge N_0$, set the parameters:
- **Nibble rounds**: subdivide each stage $s \in \{1, \dots, K\}$ (with $\Delta_s > 0$) into $m_s := \lceil \Delta_s \cdot n^{\eta/5} \rceil$ equal sub-rounds of density increment $\Delta \rho_q := \Delta_s / m_s \in [\frac{1}{2} n^{-\eta/5}, n^{-\eta/5}]$. This produces $R := \sum_{s=1}^K m_s = \Theta_{K, B}(n^{\eta/5})$ rounds $q = 1, \dots, R$, with stage index $s(q) \in \{1, \dots, K\}$, active rectangle $R_{(q)} := R_{s(q)}$, and scalar density clock
  $$
  \Lambda_q := \sum_{j=1}^q \Delta \rho_j \in \big[0, K B\big], \qquad \Lambda_q - \Lambda_{q-1} = \Delta \rho_q.
  $$
  Define the continuous density at round $q$ by $\rho(t^{(q)}) := \sum_{j=1}^q \Delta \rho_j \mathbf{1}_{R_{(j)}}$ (so $\rho(t^{(q)}) \le \rho_{s(q)}$ pointwise, and hence $\alpha_{\rho(t^{(q)})}(v/n) \le 1 - \eta$ for every $v \in \mathcal{A}_q := \bigcup_{s \ge s(q)} (R_s \cap G_n)$, the set of **active and future vertices** at round $q$).
- **Constant short/long compensator cutoff**:
  $$
  A_0 := \left\lceil \frac{10^5 B}{\eta^2} \right\rceil = O_{B, \eta}(1) \qquad \text{(an absolute constant independent of } n\text{!)}.
  $$
- **Medium / Tier-3 line cutoff**: $a_* := \lceil n^{\eta/4} \rceil$.

For every admissible primitive lattice line $L$ intersecting $G_n$ and every round $q \in \{0, \dots, R\}$, define its **exact discrete cumulative load**:
$$
\mu_L^{\text{disc}}(q) := \sum_{j=1}^q \Delta \rho_j \cdot \frac{|L \cap R_{(j)}|}{n}.
$$
Because $|L \cap R_s| = \frac{n \ell_{L/n}(R_s)}{a(L)} \pm 2$ for every rectangle $R_s$, we have $|\mu_L^{\text{disc}}(q) - \mu_{\rho(t^{(q)})}(L/n)| \le \frac{2 K B}{n}$. Thus for all $n \ge N_0$ and all lines $L$, $\mu_L^{\text{disc}}(q) \le 1.98 + \frac{2 K B}{n} \le 2 - \frac{\eta}{2}$. Here $L/n$ is the rescaled real line and $\ell$ measures length in its dominant coordinate. The lattice points along it are spaced $a(L)/n$ apart in this coordinate. An interval count differs from its length divided by this spacing by at most two.

For every short line $L$ with $1 \le a(L) \le A_0$, let $u_L(q) \ge 0$ be the unique solution to the exact 3-state saturation ODE:
$$
2 - \big(2 + u_L(q)\big) e^{-u_L(q)} = \mu_L^{\text{disc}}(q),
$$
and define $p_0(L, q) := e^{-u_L(q)}$, $p_1(L, q) := u_L(q) e^{-u_L(q)}$, and $\psi(L, q) := (1 + u_L(q)) e^{-u_L(q)}$. Write $\Delta u_L(q) := u_L(q) - u_L(q-1)$.

**Lemma 3.1 (Exact 3-State ODE Properties).** *For every $u \ge 0$ with $\mu(u) = 2 - (2+u)e^{-u}$ and $\psi(u) = (1+u)e^{-u}$:*
1. $\mu'(u) = \psi(u) > 0$, $\psi'(u) = -u e^{-u} \in [-e^{-1}, 0]$, and hence for every $1 \le a(L) \le A_0$ and round $q \ge 1$,
   $$
   \Delta u_L(q) = \frac{\Delta \rho_q \cdot |L \cap R_{(q)}|}{n \cdot \psi(L, q-1)} + O_\eta\!\big((\Delta \rho_q)^2\big).
   $$
2. *For all $\mu \in [0, 2 - \frac{\eta}{2}]$:* $\psi(u) = \frac{1+u}{2+u}(2 - \mu) \ge \frac{2 - \mu}{2} \ge \frac{\eta}{4}$, and $u \le u_{\max}(\eta) := 2\log(8/\eta)$.
3. *For every $v \in G_n$, $q \in \{0, \dots, R\}$, and any cutoffs $1 \le A_1 < A_2 \le n$:*
   $$
   \frac{1}{2} \sum_{\substack{L \ni v \\ A_1 < a(L) \le A_2}} \big(\mu_L^{\text{disc}}(q)\big)^2 = \alpha_{\rho(t^{(q)})}(v/n) \log\frac{A_2}{A_1} + O_{K, B}(1).
   $$

*Proof.* (1)–(2) follow directly by differentiation and Taylor's theorem since $|\mu''(u)| = |\psi'(u)| \le e^{-1}$ and $\psi \ge \eta/4$ on the indicated range. For the stated bound on $u$, at $u=2\log(8/\eta)$ one has $(2+u)e^{-u}<\eta/2$ for the fixed $\eta=0.004$. For (3), since $|\mu_L^{\text{disc}}(q) - \mu_{\rho(t^{(q)})}(L/n)| \le \frac{2 K B}{n}$ and $\sum_{a=1}^n \frac{4\varphi(a)}{a n} \le 4$, $\sum_{a=1}^n \frac{4\varphi(a)}{n^2} \le 4$, replacing $\mu_L^{\text{disc}}(q)^2$ by $\mu_{\rho(t^{(q)})}(L/n)^2$ incurs at most $O_{K, B}(1)$ total error. Then Lemma 2.2 combined with Corollary 2.2a ($V(F_1), V(F_2) \le 40 K B^2$ uniformly in $v/n \in [0, 1]^2$) yields (3). $\square$

### 3.2 Definition of the Raw-Open Decoupled Compensated Nibble

Initialize $W_{\le 0} := \emptyset$, $S_0 := \emptyset$, $O_0 := G_n$, and $Z_0(v) := 1$ for all $v \in G_n$. Let $\mathcal{F}_q$ be the $\sigma$-algebra generated by rounds $1, \dots, q$.

At each round $q = 1, \dots, R$:
1. **Compensated sampling probabilities**: For each $w \in O_{q-1} \cap R_{(q)}$, set
   $$
   p_q(w) := \min\!\left(1,\ \frac{\Delta \rho_q}{n \cdot Z_{q-1}(w)}\right).
   $$
   Set $p_q(w)=0$ outside the candidate set. On a candidate with $Z_{q-1}(w)=0$ set $p_q(w)=1$ to define the process on all histories. All estimates involving reciprocals are stopped before this convention can be needed.
2. **Independent Bernoulli nibble**: Form $W_q \subseteq O_{q-1} \cap R_{(q)}$ by including each $w \in O_{q-1} \cap R_{(q)}$ **independently** with probability $p_q(w)$ (indicator $I_w \in \{0, 1\}$).
3. **Raw-open update (zero conflict-deletion feedback!)**: Set
   $$
   W_{\le q} := W_{\le q-1} \cup W_q, \qquad O_q := \big\{v \in G_n \setminus W_{\le q} : \forall L \ni v,\ |L \cap W_{\le q}| \le 1\big\}.
   $$
4. **Separate output conflict deletion**: Let $W'_q \subseteq W_q$ be the set of all $w \in W_q$ that do not lie in any collinear triple inside $W_{\le q-1} \cup W_q$, and set $S_q := S_{q-1} \cup W'_q \subseteq W_{\le q}$.
   - **Deterministic Collinear-Triple-Freeness of $S_R$**: Suppose distinct $x, y, z \in S_R$ lie on a line $L$, added in rounds $r_1 \le r_2 \le r_3$. If $r_2 < r_3$, then $|L \cap W_{\le r_2}| \ge |\{x, y\}| = 2$, so $z \notin O_{r_2} \supseteq O_{r_3 - 1}$, contradicting $z \in W_{r_3}$. If $r_2 = r_3$, then $\{x, y, z\} \subseteq W_{\le r_2 - 1} \cup W_{r_2}$ is a collinear triple containing $y, z \in W_{r_2}$, contradicting $y, z \in W'_{r_2}$. Hence $S_R$ is **deterministically collinear-triple-free**.
5. **Predictable compensator.** For every $v\in G_n$ compute the following quantity from the history before round $q$. It is fixed when conditioning on $\mathcal F_{q-1}$.
   $$
   Z_q(v) := \underbrace{\left(\prod_{\substack{L \ni v \\ 1 \le a(L) \le A_0}} \psi(L, q)\right)}_{Z_q^{(\le A_0)}(v)} \cdot \underbrace{\left(\prod_{j=1}^{q} \prod_{\substack{w \in (O_{j-1} \cap R_{(j)}) \setminus \{v\} \\ a(v, w) > A_0,\ |(L(v, w) \setminus \{v\}) \cap W_{\le j-1}| = 1}} \big(1 - p_j(w)\big)\right)}_{Z_q^{(> A_0)}(v)}.
   $$
   *(Crucial measurability and non-self-pollution properties: $Z_q(v)$ depends only on $\mathcal{F}_{q-1}$. Moreover, excluding $v$ from the line-activation condition $|(L(v, w) \setminus \{v\}) \cap W_{\le j-1}| = 1$ agrees identically with $|L(v, w) \cap W_{\le j-1}| = 1$ whenever $v \in O_{j-1}$, while preventing any vertex $v \in W_{\le j-1}$ from self-activating all lines through itself!)*

For any primitive line $L'$ passing through $v$, define the leave-$L'$-out compensator $Z_{q, \setminus L'}(v)$ by omitting $L'$ from the corresponding product, and define the vertex-independent line factor:
$$
\psi_{\text{eff}}(L', q) := \begin{cases} \psi(L', q) & \text{if } 1 \le a(L') \le A_0, \\[4pt] \Gamma_q(L') := \displaystyle\prod_{\substack{1 \le j \le q \\ |L' \cap W_{\le j-1}| = 1}} \prod_{w \in L' \cap O_{j-1} \cap R_{(j)}} \big(1 - p_j(w)\big) & \text{if } a(L') > A_0. \end{cases}
$$
Then $Z_q(v) = Z_{q, \setminus L'}(v) \cdot \psi_{\text{eff}}(L', q)$ identically if $1 \le a(L') \le A_0$. For $a(L') > A_0$ on histories with $p_j(w)\le p_{\max}=n^{-1.1\eta}$ for every relevant draw, and any vertex $v \in O_q$ (which satisfies $v \notin W_{\le j-1}$ for all $j \le q$, so $|(L' \setminus \{v\}) \cap W_{\le j-1}| = |L' \cap W_{\le j-1}|$ for all $j \le q$), excluding $w = v$ gives
$$
\frac{Z_q(v)}{Z_{q, \setminus L'}(v)} = \Gamma_q(L'; v) = \psi_{\text{eff}}(L', q) \cdot \prod_{\substack{1 \le j \le q:\ |L' \cap W_{\le j-1}| = 1 \\ v \in O_{j-1} \cap R_{(j)}}} \big(1 - p_j(v)\big)^{-1} = \psi_{\text{eff}}(L', q) \cdot \big(1 + O(R p_{\max})\big).
$$

The stopping rule in §4.2 ensures the required cap, and $Rp_{\max}=o(1)$.

### 3.3 Exact 3-State Product-Harmonic Martingale Weight

Fix any target round $q^* \in \{0,1,\dots,R\}$. For any short line $L$ ($1 \le a(L) \le A_0$) and round $q \le q^*$, let $u := u_L(q)$, $u^* := u_L(q^*)$, and $\Delta u_{\text{rem}} := u^* - u \ge 0$. Define the exact 3-state harmonic survival ratio:
$$
\tilde{h}_L(s,\, q;\, q^*) := \begin{cases} \dfrac{(1 + u)(1 + \Delta u_{\text{rem}})}{1 + u^*} & \text{if } s = 0, \\[8pt] \dfrac{1 + u}{1 + u^*} & \text{if } s = 1, \\[6pt] 0 & \text{if } s \ge 2. \end{cases}
$$
Because $0 \le u \le u^* \le u_{\max}(\eta) = 2\log(8/\eta)$ and there are at most $4 A_0^2 = O_{B, \eta}(1)$ lines $L \ni v$ with $1 \le a(L) \le A_0$, the product-harmonic weight
$$
\Phi_{q^*}(v; q) := \prod_{\substack{L \ni v \\ 1 \le a(L) \le A_0}} \tilde{h}_L\big(|(L \setminus \{v\}) \cap W_{\le q}|,\, q;\, q^*\big)
$$
satisfies the deterministic constant bounds on every open vertex $v \in O_q$ (where $|(L \setminus \{v\}) \cap W_{\le q}| = |L \cap W_{\le q}| \in \{0, 1\}$ for all $L \ni v$):
$$
C_\Phi^{-1} \le \Phi_{q^*}(v; q) \le C_\Phi := \big(1 + u_{\max}(\eta)\big)^{4 A_0^2} = O_{B, \eta}(1), \qquad \Phi_{q^*}(v; q^*) \equiv 1.
$$
The exact same deterministic bounds hold for the leave-$L'$-out weight $\Phi_{q^*, \setminus L'}(v; q)$ (omitting $L'$ from the product) on $O_q^{(\setminus L')} := \{x \in L' \cap R_s : \forall L \ni x,\ L \ne L',\ |(L \setminus \{x\}) \cap W_{\le q}| \le 1\}$.

**Lemma 3.2 (Exact One-Step Harmonic Factorization).** *Let $L$ be any short line with $1 \le a(L) \le A_0$, fix $v \in L$, and let $V_q(L) := (L \setminus \{v\}) \cap O_{q-1} \cap R_{(q)}$, $X_L := |V_q(L) \cap W_q|$, and $\Delta u_L^{\text{act}} := \sum_{w \in V_q(L)} p_q(w)$. Suppose $\big|\Delta u_L^{\text{act}} - \Delta u_L(q)\big| \le \delta_L$ and $\max_w p_q(w) \le p_{\max}$. Then conditioned on $\mathcal{F}_{q-1}$, for $s := |(L \setminus \{v\}) \cap W_{\le q-1}| \in \{0, 1\}$:*
$$
\mathbb{E}\!\left[\tilde{h}_L(s + X_L,\, q;\, q^*) \cdot \frac{\psi(L, q-1)}{\psi(L, q)} \;\Big|\; \mathcal{F}_{q-1}\right] = \tilde{h}_L(s,\, q-1;\, q^*) \cdot \Big(1 + O_\eta\big(\delta_L + (\Delta u_L(q))^2 + p_{\max}\big)\Big).
$$
*Moreover, for any fixed $v \in O_{q-1}$, because $\{V_q(L) : L \ni v\}$ and $\{v\}$ are **mutually pairwise disjoint** and $W_q$ is a product measure on $O_{q-1} \cap R_{(q)}$, the random variables $\{X_L : L \ni v\}$ and $I_v$ are **exactly mutually independent** conditioned on $\mathcal{F}_{q-1}$.*

*Proof.* Write $h_L(s, q) := \tilde{h}_L(s, q; q^*) \frac{\psi(L, q^*)}{\psi(L, q)}$, so $h_L(0, q) = (1 + u^* - u_L(q)) e^{-(u^* - u_L(q))}$, $h_L(1, q) = e^{-(u^* - u_L(q))}$, and $h_L(s,q)=0\text{ for }s\ge2$. Since $X_L$ is a sum of independent Bernoullis with mean $\Delta u_L^{\text{act}}$ and max probability $p_{\max}$,
write $a=\Delta u_L^{\rm act}$, $b=\Delta u_L(q)$ and $d=u^*-u_L(q)$. Replace each Bernoulli of parameter $p$ by an independent Poisson variable of mean $p$. Its total variation error is $p(1-e^{-p})\le p^2$, by comparing the masses at 0, 1 and above 1. Thus bounded expectations of $h_L\in[0,1]$ change by at most $p_{\max}a$. For $a\le2$ this is $O(p_{\max})$. With a Poisson increment of mean $a$ the expectations from states 0 and 1 are respectively $(1+d+a)e^{-(d+a)}$ and $e^{-(d+a)}$. Both functions have derivative bounded in absolute value by one. Replacing $a$ by $b$ therefore costs at most $\delta_L$ and gives exactly $h_L(s,q-1)$. If $a>2$, then $b\le1$ for sufficiently large $n$, so $\delta_L>1$ and boundedness suffices. Finally $h_L(s,q-1)\ge e^{-u_{\max}}$ for the two starting states, giving a relative error $O_\eta(\delta_L+p_{\max})$.

Dividing by $\psi(L, q^*)/\psi(L, q-1)$ yields the claim. Mutual independence across $L \ni v$ is immediate because distinct lines meet only at $v$ and $O_q$ has no conflict-deletion coupling. $\square$

---

## Part IV — Self-Contained Concentration Tools & Inductive Stopping-Time Closure

### 4.1 Self-Contained Variance-Weighted Typical Bounded Differences & Stopping Time $\tau$

We use the following exposure argument with the maximal form of Freedman’s inequality.

**Lemma 4.0 (Self-Contained Variance-Weighted Typical Bounded Differences).** *Let $I = (I_1, \dots, I_N) \in \{0, 1\}^N$ be independent Bernoulli random variables with $\Pr(I_k = 1) = p_k$. Let $f : \{0, 1\}^N \to \mathbb{R}$ satisfy $|f(x)| \le F_{\max}$ everywhere. Let $\Gamma^{(-1)} \subseteq \Gamma \subseteq \{0, 1\}^N$ be **decreasing** (down-closed) events such that flipping any single coordinate from $0$ to $1$ on $\Gamma^{(-1)}$ stays inside $\Gamma$, and $\gamma := \Pr(I \notin \Gamma^{(-1)}) \le n^{-40}$. Suppose that for every $x \in \Gamma$ and every coordinate $k \in \{1, \dots, N\}$, letting $x^{(k \leftarrow b)}$ set coordinate $k$ to $b$:*
$$
\big|f(x^{(k \leftarrow 1)}) - f(x^{(k \leftarrow 0)})\big| \le \min\!\big(M_{\text{jump}},\ c_k^{(1)} + c_k^{(2)}(x)\big),
$$
*where $M_{\text{jump}} > 0$ and $c_k^{(1)} \ge 0$ are deterministic constants and $c_k^{(2)}(x) \ge 0$ satisfies $\sum_{k=1}^N p_k \big(c_k^{(1)} + \mathbb{E}[c_k^{(2)}(I) \mathbf{1}_{I \in \Gamma} \mid I_{<k}]\big) \mathbf{1}_{k < \sigma} \le S_{\text{var}}$ deterministically, where $\sigma \in \{1, \dots, N+1\}$ is the **predictable** stopping time defined as the smallest $k \in \{1, \dots, N\}$ such that $(I_{<k}, 0_{\ge k}) \notin \Gamma^{(-1)}$ or $\Pr(I \notin \Gamma^{(-1)} \mid I_{<k}) > n^{-15}$ (setting $\sigma = N+1$ if neither occurs; note $\{k < \sigma\} = \bigcap_{m=1}^k \{\sigma \ne m\} \in \sigma(I_{<k})$ is strictly predictable!). Define the Lipschitz extension $\tilde{f}(x) := \inf_{y \in \Gamma} \big(f(y) + M_{\text{jump}} \|x - y\|_1\big)$ and the predictably stopped Doob martingale $X_k := \sum_{j=1}^k \mathbf{1}_{j < \sigma} (I_j - p_j) \Delta_j$, where $\Delta_j := \mathbb{E}[\tilde{f}(I^{(j \leftarrow 1)}) - \tilde{f}(I^{(j \leftarrow 0)}) \mid I_{<j}]$. Then:*
1. $\tilde{f}(x) = f(x)$ *for all* $x \in \Gamma$, *and* $|\mathbb{E}[\tilde{f}(I)] - \mathbb{E}[f(I)]| \le \gamma (2 F_{\max} + N M_{\text{jump}})$.
2. $\Pr(\sigma \le N) \le (n^{15} + 1) \gamma$, *and on* $\{I \in \Gamma\} \cap \{\sigma = N + 1\}$ *we have* $X_N = f(I) - \mathbb{E}[\tilde{f}(I)]$.
3. *Deterministically for every $k = 1, \dots, N$:*
   $$
   |X_k - X_{k-1}| \le M_{\text{jump}}, \qquad \sum_{k=1}^N \operatorname{Var}(X_k - X_{k-1} \mid I_{<k}) \le M_{\text{jump}} \big(S_{\text{var}} + n^{-15} N M_{\text{jump}}\big).
   $$
   *Moreover, on $\{k < \sigma\}$, the exposed prefix satisfies $(I_{<k}, 0_{\ge k}) \in \Gamma^{(-1)} \subseteq \Gamma$ deterministically (and even the full exposed set $W_{<\sigma} := \{j < \sigma : I_j = 1\}$ lies deterministically in $\Gamma$, since at $m = \sigma - 1 < \sigma$, $(I_{<m}, 0_{\ge m}) \in \Gamma^{(-1)}$ and flipping at most coordinate $m$ stays inside $\Gamma$).*
*Moreover, concatenating the predictably stopped round-exposure martingales $(X_{q, k})$ across rounds $q = 1, \dots, q^*$ (each conditioned on $\mathcal{F}_{q-1}$) yields a single martingale to which standard Freedman's inequality applies directly.*

*Proof.*
1. For any $x, y \in \Gamma$, since $\Gamma$ is decreasing, $z := x \wedge y \in \Gamma$ and every point on the coordinatewise Hamming paths $x \to z$ and $z \to y$ lies in $\Gamma$. By the triangle inequality, $|f(x) - f(y)| \le M_{\text{jump}} \|x - y\|_1$, so $\tilde{f}(x) = f(x)$ on $\Gamma$. Globally, for any $x, x' \in \{0, 1\}^N$ differing only at $k$, $\|x' - y\|_1 \le \|x - y\|_1 + 1$ for all $y \in \Gamma$, hence $|\tilde{f}(x') - \tilde{f}(x)| \le M_{\text{jump}}$ **everywhere on $\{0, 1\}^N$**. Off $\Gamma$, $|\tilde{f}(x) - f(x)| \le 2 F_{\max} + N M_{\text{jump}}$, giving (1).
2. Let $Y_k := \Pr(I \notin \Gamma^{(-1)} \mid I_{\le k})$ ($k = 0, \dots, N$), a non-negative martingale with $\mathbb{E}[Y_0] = \gamma$. By Doob's maximal inequality, $\Pr(\max_{0 \le k < N} Y_k > n^{-15}) \le n^{15} \gamma$. Also $(I_{<k}, 0_{\ge k}) \notin \Gamma^{(-1)} \implies I \notin \Gamma^{(-1)}$ (since $\Gamma^{(-1)}$ is decreasing), which has probability $\gamma$. Thus $\Pr(\sigma \le N) \le (n^{15} + 1)\gamma$. When $\sigma = N+1$, $X_N = \tilde{f}(I) - \mathbb{E}[\tilde{f}(I)]$, which equals $f(I) - \mathbb{E}[\tilde{f}(I)]$ on $\{I \in \Gamma\}$.
3. Because $\{k < \sigma\} \in \sigma(I_{<k})$, $(X_k)$ is an exact martingale with $X_k - X_{k-1} = \mathbf{1}_{k < \sigma} (I_k - p_k) \Delta_k$. Since $\tilde{f}$ is globally $M_{\text{jump}}$-Lipschitz, $|\Delta_k| \le M_{\text{jump}}$ deterministically. Furthermore, if $I \in \Gamma^{(-1)}$, then $I^{(k \leftarrow 1)} \in \Gamma$ (by definition of $\Gamma^{(-1)}$) and $I^{(k \leftarrow 0)} \in \Gamma$ (since $\Gamma$ is decreasing), so $|\tilde{f}(I^{(k \leftarrow 1)}) - \tilde{f}(I^{(k \leftarrow 0)})| = |f(I^{(k \leftarrow 1)}) - f(I^{(k \leftarrow 0)})| \le c_k^{(1)} + c_k^{(2)}(I)$. Off $\Gamma^{(-1)}$, the difference is at most $M_{\text{jump}}$, and on $\{k < \sigma\}$ we have $\sigma \ne k$ so $\Pr(I \notin \Gamma^{(-1)} \mid I_{<k}) \le n^{-15}$ deterministically. Therefore on $\{k < \sigma\}$,
   $$
   |\Delta_k| \le c_k^{(1)} + \mathbb{E}\big[c_k^{(2)}(I) \mathbf{1}_{I \in \Gamma} \mid I_{<k}\big] + n^{-15} M_{\text{jump}},
   $$
   and $\sum_{k=1}^N \operatorname{Var}(X_k - X_{k-1} \mid I_{<k}) = \sum_{k=1}^N p_k(1 - p_k) \Delta_k^2 \mathbf{1}_{k < \sigma} \le M_{\text{jump}} \sum_{k=1}^N p_k |\Delta_k| \mathbf{1}_{k < \sigma} \le M_{\text{jump}}(S_{\text{var}} + n^{-15} N M_{\text{jump}})$. $\square$

**Using the lemma across rounds.** Stop also at any specified predictable outer test. Use the maximal form of Freedman's inequality on the concatenated increments, applied in both signs when needed. For jump bound $M$, deterministic total conditional variance bound $V$, and $\lambda>0$, the two-sided probability of reaching deviation $\lambda$ at any prefix is at most $2\exp(-\lambda^2/(2(V+M\lambda/3)))$. Unused bits may be exposed at the end of the round with zero increment. For functions ignoring some coordinates use the section of the decreasing good events with those coordinates set to zero. Its failure probability cannot increase.

In the applications $\gamma\le n^{-150}$, $N\le n^2$ per round and each one-round observable is bounded by $O(n^4)$ on eligible histories for all possible draws, by the predictable denominator bounds below and bounded harmonic weights. Thus the accumulated shift of centers is $O(Rn^{-150}(n^4+n^2M))$, the extra variance is at most $Rn^{-13}M^2$, and the probability of an exceptional round is at most $Rn^{-134}$ for large $n$. These terms fit within the slack of the bounds below. If a deviation test checks the preceding round, the first crossing step is included. A maximal bound strictly inside the barrier therefore rules out that crossing up to any other stop.

---

### 4.2 The Four Invariants and Stopping Time $\tau$

Define the deterministic error envelope using the scalar density clock $\Lambda_q = \sum_{j=1}^q \Delta \rho_j \in [0, K B]$:
$$
e_q := n^{-0.15 \eta} \exp\!\big(C_{\text{gron}} \Lambda_q\big),
$$
where $C_{\text{gron}} = C_{\text{gron}}(B, \eta) = O_{B, \eta}(1)$ is an absolute constant specified in Proposition 4.5 below. Because $\Lambda_R \le K B$ is a constant independent of $n$, $\exp(C_{\text{gron}} \Lambda_R) = O_{K, B, \eta}(1)$, so for all $n \ge N_0$ and all $q \in \{0, \dots, R\}$:
$$
n^{-0.15 \eta} \le e_q \le n^{-0.14 \eta}.
$$

Set $\mathcal A_0=G_n$. Recall $\mathcal{A}_q := \bigcup_{s \ge s(q)} (R_s \cap G_n)$ (the active and future vertices at round $q$). For any $v \in \mathcal{A}_q$, active/future rectangles $R_s, R_{s'}$ ($s, s' \ge s(q)$), and target horizon $q^* \in \{q, \dots, R\}$, define the **strictly off-diagonal two-horizon** Tier-3 open 3-edge degree and active 2-edge degree:
$$
\mathcal{Q}_{> a_*}^{(q^*)}(v; q, R_s, R_{s'}) := \sum_{\substack{L \ni v \\ a(L) > a_*}} \sum_{\substack{u \in (L \setminus \{v\}) \cap O_q \cap R_s \\ w \in (L \setminus \{v\}) \cap O_q \cap R_{s'},\ u \ne w}} \frac{\Phi_{q^*}(w; q)}{n^2 Z_q(u) Z_q(w)}, \qquad \mathcal{Q}_{> a_*}(v; q, R_s, R_{s'}) := \mathcal{Q}_{> a_*}^{(q)}(v; q, R_s, R_{s'}),
$$

$$
D_{> a_*}(v; q, R_s) := \sum_{\substack{L \ni v:\ a(L) > a_* \\ |(L \setminus \{v\}) \cap W_{\le q}| = 1}} \sum_{w \in (L \setminus \{v\}) \cap O_q \cap R_s} \frac{1}{n Z_q(w)},
$$
with **exact discrete off-diagonal targets**:
$$
\widehat{\mathcal{Q}}^{\text{disc}}_{> a_*}(v; R_s, R_{s'}) := \sum_{\substack{L \ni v \\ a(L) > a_*}} \sum_{\substack{u \in (L \setminus \{v\}) \cap R_s \\ w \in (L \setminus \{v\}) \cap R_{s'},\ u \ne w}} \frac{1}{n^2}, \qquad \widehat{D}^{\text{disc}}_{> a_*}(v; q, R_s) := \sum_{j=1}^{q} \Delta \rho_j \cdot \widehat{\mathcal{Q}}^{\text{disc}}_{> a_*}(v; R_{(j)}, R_s).
$$
Notice immediately that $\mathcal{Q}_{> a_*}^{(q^*)}(v; q, R_s, R_{s'})$ is **$\mathcal{F}_q$-measurable**, reduces to the unweighted $\mathcal{Q}_{> a_*}(v; q, R_s, R_{s'})$ when $q^* = q$ (since $\Phi_q(w; q) \equiv 1$ on $O_q$), and satisfies $\mathcal{Q}_{> a_*}^{(q^*)}(v; 0, R_s, R_{s'}) = \widehat{\mathcal{Q}}^{\text{disc}}_{> a_*}(v; R_s, R_{s'})$ and $D_{> a_*}(v; 0, R_s) = \widehat{D}^{\text{disc}}_{> a_*}(v; 0, R_s) = 0$ identically at $q = 0$ (since $\tilde{h}_L(0, 0; q^*) \equiv 1$)!

Define the **stopping time** $\tau \in \{1, \dots, R+1\}$ to be the smallest round $q \in \{1, \dots, R\}$ at which **any** of the following four invariants fails (setting $\tau = R+1$ if all hold for all $q = 1, \dots, R$):

- **(G1) Pairwise Overlap, Point-Line Hitting Caps, & Medium Active Line Bounds**:
  - For all distinct $x_1, x_2 \in G_n$:
    $$
    Y(x_1, x_2; q) := \Big|\big\{z \in G_n \setminus L(x_1, x_2) : \exists \text{ distinct } s_1, s_2 \in W_{\le q} \text{ with } s_1 \in L(x_1, z) \setminus \{x_1\} \text{ and } s_2 \in L(x_2, z) \setminus \{x_2\}\big\}\Big| \le n^{\eta/2}.
    $$
  - For all pairs $(w, L)$ with $w \in G_n \setminus L$ and all active/future rectangles $R_s$ ($s \ge s(q)$):
    $$
    C_q(w, L) := \big|H(w, L) \cap W_{\le q}\big| \le n^{\eta/10}, \qquad H^*(w, L; q, R_s) := \sum_{u \in H(w, L) \cap O_q \cap R_s} \frac{1}{n Z_q(u)} \le n^{\eta/20}.
    $$
  - For all $v \in G_n$:
    $$
    N_{\text{med}}(v; q) := \big|\{L \ni v : a(L) \le a_*,\ |(L \setminus \{v\}) \cap W_{\le q}| \ge 1\}\big| \le 30 B n^{\eta/4}, \qquad D_{\le a_*}(v; q) := \sum_{\substack{L \ni v:\ 1 \le a(L) \le a_* \\ |(L \setminus \{v\}) \cap W_{\le q}| \ge 1}} \frac{1}{a(L)} \le C_{\text{med}} \log n,
    $$
    where $C_{\text{med}} := 40 B + 3$.
- **(G2) Tier-3 Line Cap**: For every primitive line $L$ with $a(L) > a_*$ and every active/future rectangle $R_s$ ($s \ge s(q)$),
  $$
  \sum_{x \in L \cap O_q \cap R_s} \frac{1}{n Z_q(x)} \le n^{-\eta/8}.
  $$
- **(G3) Low & Medium Line Counts ($1 \le a(L) \le a_*$)**: For every primitive line $L$ with $1 \le a(L) \le a_*$ that is unsaturated ($|L \cap W_{\le q}| \le 1$) and every active/future rectangle $R_s$ ($s \ge s(q)$),
  $$
  \left|\sum_{x \in L \cap O_q \cap R_s} \frac{1}{n Z_q(x)} - \frac{|L \cap R_s|}{n \cdot \psi_{\text{eff}}(L, q)}\right| \le \frac{e_q}{\psi_{\text{eff}}(L, q)} \cdot \max\!\left(\frac{|L \cap R_s|}{n},\ n^{-\eta/4}\right).
  $$
- **(G4) One-Sided Compensator Lower Bound & Tier-3 Pair Concentration and Active Degree Upper Bound**: For every $v \in \mathcal{A}_q$, all active/future rectangles $R_s, R_{s'}$ ($s, s' \ge s(q)$), and every target horizon $q^* \in \{q, \dots, R\}$,
  $$
  -\log Z_q(v) \le \left(\alpha_{\rho(t^{(q)})}(v/n) + \frac{\eta}{10}\right) \log n, \qquad \big|\mathcal{Q}_{> a_*}^{(q^*)}(v; q, R_s, R_{s'}) - \widehat{\mathcal{Q}}^{\text{disc}}_{> a_*}(v; R_s, R_{s'})\big| \le n^{-\eta/18},
  $$
   and for every $v\in\mathcal A_q$ and $s\ge s(q)$,
   $$
   D_{>a_*}(v;q,R_s)\le\widehat D^{\rm disc}_{>a_*}(v;q,R_s)+n^{-\eta/20}.
   $$
   We need the upper tail only. When $v\in W_{\le q}$ a line with one witness other than $v$ already contains two raw points and contributes zero. Thus the same upper bound applies to selected centers. All future rectangles are retained in this argument.

Notice that $\{\tau \ge q\}$ is **$\mathcal{F}_{q-1}$-measurable** (it asserts (G1)–(G4) held at rounds $0, 1, \dots, q-1$). On $\{\tau \ge q\}$, Corollary 1.3(4) and (G4) imply that for every $w \in \mathcal{A}_{q-1}$ (in particular every $w \in R_{(q)}$):
$$
Z_{q-1}(w) \ge n^{-(1 - 0.9 \eta)}, \qquad \frac{1}{n Z_{q-1}(w)} \le n^{-0.9 \eta}, \qquad w\in O_{q-1}\cap R_{(q)}\ \Longrightarrow\ p_q(w) = \frac{\Delta \rho_q}{n Z_{q-1}(w)} \le n^{-1.1 \eta} \ll 1.
$$
For short lines $\psi\ge\eta/4$. Write $b_{L,j}=\sum_{w\in L}p_j(w)$ and use this as the full-line load whenever no excluded vertices are indicated. For $A_0<a(L)\le a_*$ put $\epsilon=\eta^2/10^4$. We claim $\Gamma_i(L)\ge1-\epsilon$ through $i=q$ on $\{\tau\ge q\}$. Suppose $i$ were the first crossing. For each $j\le i$ with exactly one old raw point, (G3) at $j-1$ gives
$$
b_{L,j}\le\frac{(1+e_{j-1})\Delta\mu_L^{\rm disc}(j)+e_{j-1}\Delta\rho_j n^{-\eta/4}}{1-\epsilon}.
$$
The same estimate holds for an empty line and a saturated line has no candidates. At time zero use the exact open count. Since the total discrete load is at most $2B/a(L)$, the sum to $i$ is at most $((1+e_R)2B/A_0+e_RKB n^{-\eta/4})/(1-\epsilon)<4B/A_0<\epsilon$ for large $n$. The product defining $\Gamma_i$ is at least one minus this sum, a contradiction. Consequently the summed load bound holds up to $q$. For short lines the same argument with denominator $\eta/4$ gives $O_{B,\eta}(1)$.

For later use, each unsaturated line of step $a\le a_*$ has weight $\sum_{x\in L\cap O_{q-1}\cap R_s}1/(nZ_{q-1}(x))=O_\eta(1/a)$ for any current or future rectangle, by (G3) and $a_*\le2n^{\eta/4}$. The same weight is zero on saturated lines. The sum of the squares of these weights over lines through a point is $O(\log n)$ by counting directions. For larger steps the off-diagonal pair sum is $O(\log n)$ by the preceding (G4), since its deterministic target is bounded by $\sum_{a\le n}4\varphi(a)(2/a)^2$. At time zero the deterministic estimates give (G1)–(G4) directly, using Lemma 2.3 for $H^*$.

For any active or future center, the weight of its old active neighbors in a fixed current or future rectangle is $O(\log n)$. For $a\le a_*$ sum the preceding $O(1/a)$ estimate using (G1). Above $a_*$ use (G4) and the bound $KB\cdot O(\log n)$ on the deterministic degree. Therefore the new long factors in $Z_q$ cost $O(\Delta\rho_q\log n)$ in negative log, and the finitely many short factors cost $O_{A_0,\eta}(\Delta\rho_q)$ by Lemma 3.1. This proves $Z_q(x)\ge Z_{q-1}(x)/2$ on eligible histories, even if the current round will fail a test. The same comparison applies with one line omitted.

To prove $\Pr(\tau \le R) = o(1)$, we bound $\sum_{q=1}^R \Pr(\text{G}k \text{ fails at } q,\ \tau \ge q)$ for $k = 1, 2, 3, 4$.

---

### 4.3 Exact Supermartingale Sub-Poisson Upper-Dominance & Closure of (G1) and (G2)

**Lemma 4.1 (Exact Supermartingale Sub-Poisson Upper-Dominance Lemma).** *Fix any integer $q \in \{1, \dots, R\}$ and constants $\ell, k \ge 0$ with $\ell + k \ge 1$. For any disjoint sets $T = \{u_1, \dots, u_\ell\} \subseteq G_n$ and $U = \{y_1, \dots, y_k\} \subseteq \mathcal{A}_q$ of distinct vertices,*
$$
\mathbb{E}\!\left[\mathbf{1}_{\tau \ge q} \cdot \mathbf{1}_{T \subseteq W_{\le q}} \cdot \prod_{i=1}^{k} \frac{\mathbf{1}_{y_i \in O_q}}{Z_q(y_i)}\right] \le C_{\ell, k, K, B, \eta} \cdot \left(\frac{B}{n}\right)^\ell,
$$
*for a constant $C_{\ell, k, K, B, \eta}$ independent of $n$ (recall $K$ is the fixed schedule constant from Part I).*

*Proof.* Fix the choice of inclusion rounds $r_1, \dots, r_\ell \in \{1, \dots, q\}$ in which each $u_j \in T$ is added to $W_{r_j}$ (necessarily $u_j \in R_{(r_j)}$, so $u_j \in \mathcal{A}_{r-1}$ for all $r \le r_j$). For each $r \in \{0, \dots, q\}$, let $T_r := \{u_j \in T : r_j = r\}$ and $U_r := U \cup \{u_j \in T : r_j > r\}$ (note $U_0 = T \cup U$, $U_q = U$, and $U_{r-1} = U_r \cup T_r$). Define the active $> A_0$ blocking neighborhood of $x \in U_r$:
$$
N_r^{(> A_0)}(x) := \big\{z \in (O_{r-1} \cap R_{(r)}) \setminus \{x\} : a(x, z) > A_0 \text{ and } |(L(x, z) \setminus \{x\}) \cap W_{\le r-1}| = 1\big\},
$$
and $M_r := \big(\bigcup_{x \in U_r} N_r^{(> A_0)}(x)\big) \setminus T_r$.

For each $r \in \{0, \dots, q\}$, define the non-negative $\mathcal{F}_r$-measurable process:
$$
X_r := \mathbf{1}_{\tau \ge r} \cdot \left(\prod_{\substack{u_j \in T \\ r_j \le r}} \frac{\mathbf{1}_{u_j \in W_{r_j}}}{C_0 \Delta \rho_{r_j} / n}\right) \cdot \left(\prod_{x \in U_r} \frac{\mathbf{1}_{x \in O_r}}{Z_r^{(> A_0)}(x)}\right) \cdot \prod_{j=1}^r \exp\!\big(-E_j\big),
$$
where $C_0 := (4/\eta)^{4 A_0^2} \ge \max_u (Z_{r-1}^{(\le A_0)}(u))^{-1}$ and $E_r$ is the $\mathcal{F}_{r-1}$-measurable overlap compensator:
$$
E_r := 2 \ell (\ell + k) p_{\max} + 2 \binom{\ell + k}{2} \left(n^{\eta/2} p_{\max} + \sum_{\substack{\{x_1, x_2\} \subseteq U_r \\ |L(x_1, x_2) \cap W_{\le r-1}| = 1}} b_{L(x_1,x_2),r}\right).
$$
On $\{\tau<r\}$ set $X_r=0$. Else condition on $\mathcal F_{r-1}$. The left side vanishes unless the past required draws occurred, $T_r$ consists of candidates and $U_r$ is still open. On the remaining histories,
$$
\{T_r\subseteq W_r,\ U_r\subseteq O_r\}\subseteq\{T_r\subseteq W_r,\ W_r\cap M_r=\varnothing\}.
$$
The right-hand event uses disjoint coordinate sets. Its probability is $\prod_{u\in T_r}p_r(u)\prod_{z\in M_r}(1-p_r(z))$. This upper bound suffices even if selecting $T_r$ forces some member of $U_r$ to close.

For $u\in T_r$ write $S_u=Z_{r-1}^{(\le A_0)}(u)$ and $L_u=Z_{r-1}^{(>A_0)}(u)$. Since $U_{r-1}=U_r\sqcup T_r$, the preceding product in $X_{r-1}$ contains $1/L_u$. The relative factor from selecting $u$ is therefore
$$
\frac{p_r(u)}{C_0\Delta\rho_r/n}\bigg/\frac1{L_u}=\frac{p_r(u)L_u}{C_0\Delta\rho_r/n}=\frac1{C_0 S_u}\le1.
$$

For the remaining open vertices let $m_z$ count their blocking neighborhoods containing $z$. Dividing the avoidance probability by their one-step long survival product leaves at most $\ell(\ell+k)$ inverse factors from $T_r$. Elsewhere it leaves $(m_z-1)_+\le\binom{m_z}{2}$ inverse factors per coordinate. For each pair $x_1,x_2$ of old open vertices, common blockers off their joining line have distinct witnesses, since the only possible common witness would be the open blocker itself. Thus (G1) bounds their number by $n^{\eta/2}$. Common blockers on the joining line require exactly one old raw point there and have total probability at most $b_{L(x_1,x_2),r}$. Using $-\log(1-p)\le2p$ bounds the entire excess by $\exp(E_r)$, canceled by the last factor in $X_r$.

Hence $\mathbb{E}[X_r \mid \mathcal{F}_{r-1}] \le X_{r-1}$ for all $r = 1, \dots, q$, so $\mathbb{E}[X_q] \le X_0 = 1$. On $\{\tau \ge q\}$:
- $\sum_{r=1}^q n^{\eta/2} p_{\max} \le R n^{-0.6\eta} = O(n^{-0.4\eta}) = o(1)$;
- For each fixed pair $\{x_1, x_2\} \subseteq T \cup U$, the single line $L_0 = L(x_1, x_2)$ has $\sum_{r=1}^q b_{L_0,r} \le O_{K, B, \eta}(1)$ (by **(G3)** if $a(L_0) \le a_*$, or **(G2)** if $a(L_0) > a_*$);
- For each $y_i \in U$, $Z_q(y_i) = Z_q^{(\le A_0)}(y_i) Z_q^{(> A_0)}(y_i) \ge C_0^{-1} Z_q^{(> A_0)}(y_i)$.

Thus $\sum_{r=1}^q E_r \le O_{\ell, k, K, B, \eta}(1)$ deterministically on $\{\tau \ge q\}$. Multiplying by $C_0^{k} \prod_{j=1}^\ell (C_0 \Delta \rho_{r_j} / n)$ and summing over all $(r_1, \dots, r_\ell)$ with $u_j \in R_{(r_j)}$ (using $\sum_{r: u_j \in R_{(r)}} \Delta \rho_r \le B$) gives the result. $\square$

**Proposition 4.2 (Closure of (G1)).** *$\sum_{q=1}^R \Pr(\text{G1 fails at } q,\ \tau \ge q) \le O(n^{-8}) = o(1)$.*

*Proof.*
1. **Bound on $C_q(w, L) = |H(w, L) \cap W_{\le q}|$**: Fix $w \in G_n \setminus L$ and $m := \lceil 200 / \eta \rceil$. By Lemma 4.1 ($\ell = m, k = 0$) and Lemma 2.3(3),
   $$
   \mathbb{E}\big[(C_q(w, L))_m \cdot \mathbf{1}_{\tau \ge q}\big] \le C_{m, B, \eta} \left(\frac{B \cdot |H(w, L)|}{n}\right)^m = O_{m, B, \eta}\big(n^{o(m)}\big).
   $$
   At threshold $n^{\eta/10}$ the falling factorial is $(1-o(1))n^{m\eta/10}$ or larger. Markov gives $n^{-20+o(1)}$ per test. There are $O(n^6)$ point-line pairs and $R=O(n^{0.0008})$ rounds, giving $O(n^{-13})$.
2. **Bound on $H^*(w, L; q, R_s) = \sum_{u \in H(w, L) \cap O_q \cap R_s} \frac{1}{n Z_q(u)}$ ($s \ge s(q)$)**: Fix $w \notin L$, $R_s$ ($s \ge s(q)$), and $m := \lceil 400 / \eta \rceil$. Expanding the $m$-th power into $j \le m$ distinct vertices $y_1, \dots, y_j \in H(w, L) \cap R_s$ with multiplicities $m_1 + \dots + m_j = m$: for each $y_i$, one factor $\frac{1}{Z_q(y_i)}$ is absorbed identically into Lemma 4.1 ($\ell = 0, k = j$), while each of the remaining $(m_i - 1)$ copies of $\frac{1}{n Z_q(y_i)}$ is bounded by $2n^{-0.9\eta}$ on $\{\tau \ge q\}$ (note $Z_q(y_i) = Z_{q-1}(y_i) (1 - O(n^{-\eta/5} \log n)) \ge \frac{1}{2} n^{-(1 - 0.9\eta)}$ on $\{\tau \ge q\}$ since $y_i \in \mathcal{A}_{q-1}$!). Summing over $y_i \in H(w, L)$ contributes $\frac{|H(w, L)|}{n} \le n^{o(1)}$ per distinct vertex, yielding $\mathbb{E}[(H^*(w, L; q, R_s))^m \mathbf{1}_{\tau \ge q}] \le C'_{m, B, \eta} n^{o(m)}$. By Markov's inequality, $\Pr(H^*(w, L; q, R_s) \ge n^{\eta/20},\ \tau \ge q) \le n^{-20+o(1)}$. Union bound over $O(n^6)$ pairs, $K$ rectangles, and $R$ rounds gives $O(n^{-13})$.
3. **Bound on $Y(x_1, x_2; q)$**: Fix distinct $x_1, x_2 \in G_n$ and $m := \lceil 40 / \eta \rceil$. Expand the $m$-th factorial moment $\mathbb{E}[(Y(x_1, x_2; q))_m \mathbf{1}_{\tau \ge q}]$: for each $z_j \notin L(x_1, x_2)$ with distinct witnesses $s_{1, j} \in (L(x_1, z_j) \setminus \{x_1\}) \cap W_{\le q}$ and $s_{2, j} \in (L(x_2, z_j) \setminus \{x_2\}) \cap W_{\le q}$, observe that $s_{1, j}, s_{2, j} \notin L(x_1, x_2)$ necessarily (if $s_{1, j} \in L(x_1, x_2)$, then since $s_{1, j} \ne x_1$, the lines $L(x_1, z_j)$ and $L(x_1, x_2)$ share two distinct points and coincide, contradicting $z_j \notin L(x_1, x_2)$; symmetrically $s_{2, j} \notin L(x_1, x_2)$). Collapse the $m$ witness pairs into $\ell \le 2m$ distinct vertices $T = \{u_1, \dots, u_\ell\} \subseteq W_{\le q} \setminus L(x_1, x_2)$, forming a directed graph $D$ on $\{1, \dots, \ell\}$ with $m$ edges $(a_j \to b_j)$ where $z_j = L(x_1, u_{a_j}) \cap L(x_2, u_{b_j}) \in G_n \setminus L(x_1, x_2)$. Every connected component $C$ of $D$ has $\ell_C \ge 2$ vertices. Pick a spanning tree $\mathcal{T}_C$ rooted at an edge $(r_1 \to r_2)$:
   - By Lemma 4.1, $\Pr(T \subseteq W_{\le q},\ \tau \ge q) \le C_{\ell, B, \eta} (B/n)^\ell$.
   - Root edge $(r_1 \to r_2)$: summing over $z \notin L(x_1, x_2)$ and $u_{r_1} \in L(x_1, z)$ ($\le 2n / a(x_1, z)$ choices) and $u_{r_2} \in L(x_2, z)$ ($\le 2n / a(x_2, z)$ choices) gives, by Lemma 2.4, $4 B^2 \sum_{z \notin L(x_1, x_2)} \frac{1}{a(x_1, z) a(x_2, z)} = O(n^{o(1)})$.
   - Each tree step adding a child $w$ adjacent to a fixed parent $p$: since $u_p \notin L(x_1, x_2)$, $L(x_1, u_p)$ avoids $x_2$ (and $L(x_2, u_p)$ avoids $x_1$), so summing over $z \in L(x_1, u_p) \cap G_n$ and $u_w \in L(x_2, z)$ gives, by Lemma 2.3(1), $O(n^{o(1)})$.
   - Multiplying over components and summing over the finitely many graphs $D$ gives $\mathbb{E}[(Y(x_1, x_2; q))_m \mathbf{1}_{\tau \ge q}] = O_{m, B, \eta}(n^{o(m)})$. By Markov's inequality, $\Pr(Y(x_1, x_2; q) \ge n^{\eta/2},\ \tau \ge q) \le n^{-19}$. Union bound over $\binom{n^2}{2}$ pairs and $R$ rounds gives $O(n^{-14})$.
4. **Bounds on $N_{\text{med}}(v; q)$ and $D_{\le a_*}(v; q)$**: Let $Y_{L, r} := \mathbf{1}\{(L \setminus \{v\}) \cap W_{\le r} \ne \emptyset\}$ and $A_{L, r} := \{(L \setminus \{v\}) \cap W_r \ne \emptyset\}$ for $1 \le a(L) \le a_*$. Across all lines $L \ni v$, the events $\{A_{L, r} : L \ni v\}$ are **exactly conditionally independent** given $\mathcal{F}_{r-1}$. Whenever $Y_{L, r-1} = 0$, $|L \cap W_{\le r-1}| \le 1$ (even if $v \in W_{\le r-1}$), so on $\{\tau \ge r\} \cap \{Y_{L, r-1} = 0\}$, **(G3)** gives $\Pr(A_{L, r} \mid \mathcal{F}_{r-1}) \le 2 \Delta \mu_L^{\text{disc}}(r) + 2 e_{r-1} \Delta \rho_r n^{-\eta/4}$ for $a(L) > A_0$ (and $\le \frac{8}{\eta} \Delta \mu_L^{\text{disc}}(r) + O(n^{-0.39\eta})$ for $a(L) \le A_0$).
   - **For $N_{\text{med}}(v; q)$**: With weight $1$ per line, $\mathbb{E}[\exp(\sum_{a(L) \le a_*} Y_{L, r}) \mid \mathcal{F}_{r-1}] \le \exp(\sum Y_{L, r-1}) \exp((e - 1) \sum_{a(L) \le a_*} \mathbf{1}_{Y_{L,r-1}=0}\Pr(A_{L, r} \mid \mathcal{F}_{r-1}))$ on $\{\tau \ge r\}$. Summing over $r = 1, \dots, q$ gives $\sum_{r=1}^q \sum_{a(L) \le a_*} \mathbf{1}_{Y_{L,r-1}=0}\Pr(A_{L, r} \mid \mathcal{F}_{r-1}) \le O_{A_0, \eta}(1) + \sum_{a=A_0+1}^{a_*} 4\varphi(a) \frac{4B}{a} + O(K B e_q n^{-\eta/4} a_*^2) \le 16 B a_* + O(n^{0.11\eta}) \le 16.1 B n^{\eta/4}$. By the stopped supermartingale theorem and Markov's inequality, $\Pr(N_{\text{med}}(v; q) \ge 30 B n^{\eta/4},\ \tau \ge q) \le \exp(-(30 - 16.1(e-1)) B n^{\eta/4}) \le \exp(-2 B n^{\eta/4}) \ll n^{-20}$.
   - **For $D_{\le a_*}(v; q)$**: The $O(A_0^2)$ short lines ($1 \le a(L) \le A_0$) deterministically contribute at most $4 A_0^2 = O_{B, \eta}(1) = o(\log n)$. For $A_0 < a(L) \le a_*$, assign each line weight $\alpha_L := \frac{1}{a(L)}$ and set $\theta := 20$. Since $\frac{20}{a(L)} \le \frac{20}{A_0} \ll 1$, we have $e^{20 / a(L)} - 1 \le \frac{40}{a(L)}$. By the exact same stopped exponential supermartingale on $\{\tau \ge r\}$:
     $$
     \mathbb{E}\!\left[\exp\!\left(20 \sum_{\substack{L \ni v \\ A_0 < a(L) \le a_*}} \frac{Y_{L, q}}{a(L)}\right) \mathbf{1}_{\tau \ge q}\right] \le \exp\!\left(\sum_{r=1}^q \sum_{\substack{L \ni v \\ A_0 < a(L) \le a_*}} \frac{40}{a(L)} \left(2 \Delta \mu_L^{\text{disc}}(r) + 2 e_{r-1} \Delta \rho_r n^{-\eta/4}\right)\right).
     $$
     Summing over $r = 1, \dots, q$: the main term is bounded by $160 B \sum_{a = A_0+1}^{a_*} \frac{4\varphi(a)}{a^2} \le 640 B \log n$ (by Lemma 2.1, since $\frac{6}{\pi^2} < 1$), and the floor term is bounded by $80 K B e_q n^{-\eta/4} \sum_{a=1}^{a_*} \frac{4\varphi(a)}{a} \le 640 K B e_q = O(n^{-0.14\eta}) = o(1)$. By Markov's inequality with threshold $(40 B + 2) \log n$:
     $$
     \Pr\!\left(\sum_{A_0 < a(L) \le a_*} \frac{Y_{L, q}}{a(L)} \ge (40 B + 2) \log n,\ \tau \ge q\right) \le \exp\!\big(-(800 B + 40) \log n + 640 B \log n + o(1)\big) \le n^{-40}.
     $$
     Adding the $4 A_0^2 \le \log n$ short lines yields $D_{\le a_*}(v; q) \le (40 B + 3) \log n = C_{\text{med}} \log n$ with failure probability $\le n^{-40}$. Union bound over $n^2$ vertices and $R$ rounds gives $O(n^{-37})$. $\square$

**Proposition 4.3 (Closure of (G2)).** *$\sum_{q=1}^R \Pr(\text{G2 fails at } q,\ \tau \ge q) \le O(n^{-9}) = o(1)$.*

*Proof.* Fix a Tier-3 line $L$ ($a(L) > a_* = \lceil n^{\eta/4} \rceil$), an active/future rectangle $R_s$ ($s \ge s(q)$), and $k := \lceil 140 / \eta \rceil$. Expanding the $k$-th power of $\sum_{x \in L \cap O_q \cap R_s} \frac{1}{n Z_q(x)}$ into $j \le k$ distinct vertices $U = \{y_1, \dots, y_j\} \subseteq L \cap R_s$ with multiplicities $m_1 + \dots + m_j = k$: one copy of $\frac{1}{Z_q(y_i)}$ per vertex is absorbed identically into Lemma 4.1 ($\ell = 0$), and the remaining $(m_i - 1)$ copies of $\frac{1}{n Z_q(y_i)}$ satisfy $\frac{1}{n Z_q(y_i)} \le 2 n^{-0.9\eta}$ on $\{\tau \ge q\}$ (since $y_i \in \mathcal{A}_{q-1}$ and $Z_q(y_i) \ge \frac{1}{2} Z_{q-1}(y_i)$). Summing over $y_i \in L \cap R_s$ ($\le 2n / a(L) \le 2 n^{1 - \eta/4}$ choices per $y_i$) yields:
$$
\mathbb{E}\!\left[\left(\sum_{x \in L \cap O_q \cap R_s} \frac{1}{n Z_q(x)}\right)^k \mathbf{1}_{\tau \ge q}\right] \le C'_{k, B, \eta} \cdot n^{-k \eta/4}.
$$
The per-test Markov bound is $O(n^{-k\eta/8})=O(n^{-17.5})$. A union bound over $O(n^4)$ lines, $K$ rectangles and $R=O(n^{0.0008})$ rounds gives $O(n^{-13})$. $\square$

---

### 4.4 Closure of (G4)

Before closing (G4) and (G3), define for every round $r \in \{1, \dots, R\}$ the **strictly off-diagonal**, **decreasing** good round-$r$ event $\Gamma_r$ on the independent Bernoulli draws $W_r \subseteq O_{r-1} \cap R_{(r)}$ (and its 1-tightened version $\Gamma_r^{(-1)}$ obtained by subtracting $1$ from the count thresholds and subtracting the single-coordinate bounds specified below for the linear tests and using the row and column tests for the quadratic form, so flipping any single coordinate $0 \to 1$ on $\Gamma_r^{(-1)}$ stays inside $\Gamma_r$):
$$
\Gamma_r := \bigcap_{\substack{v \in \mathcal{A}_{r-1},\ L' \\ v \notin L'}} \Big\{|H(v, L') \cap W_r| \le n^{\eta/10}\Big\} \;\cap\; \bigcap_{x \in \mathcal{A}_{r-1}} \left\{\sum_{w' \in W_r \setminus \{x\}} \Delta u_{L(x, w') \setminus \{x, w'\}}^{\text{act}}(r) \le n^{-\eta/5} (\log n)^2\right\}
$$

$$
\cap\; \bigcap_{\substack{v \in \mathcal{A}_{r-1} \\ s \ge s(r)}} \left\{\sum_{z' \in W_r \setminus \{v\}} \sum_{u \in (L(v, z') \setminus \{v, z'\}) \cap O_{r-1} \cap R_s} \frac{1}{n Z_{r-1}(u)} \le (\log n)^2\right\}
$$

$$
\cap\; \bigcap_{\substack{v \in \mathcal{A}_{r-1},\ z \in O_{r-1} \cap R_{(r)} \\ s \ge s(r)}} \left\{\sum_{z' \in W_r \setminus \{z\}} \sum_{w \in (L(z, z') \setminus \{z, z'\}) \cap N_r^{(> a_*)}(v; R_s)} \frac{1}{n Z_{r-1}(w)} \le n^{-\eta/8} (\log n)^2\right\}
$$

$$
\cap\; \bigcap_{\substack{v \in \mathcal{A}_{r-1},\ z \in (O_{r-1} \cap R_{(r)}) \setminus \{v\} \\ s \ge s(r)}} \Big\{J_1(v, z, R_s; W_r) \le n^{-\eta/8} (\log n)^2,\quad N_{\text{med}}^{\text{fresh}}(z; W_r) \le n^{0.1\eta},\quad F_{\text{nc}}(v, z, R_s; W_r) \le n^{-\eta/8}(\log n)^2,\quad \max_x (R_x + C_x) \le 2 n^{-0.4\eta}\Big\},
$$
where:
- $\Delta u_{L(x, w') \setminus \{x, w'\}}^{\text{act}}(r) := \sum_{u \in (L(x, w') \setminus \{x, w'\}) \cap O_{r-1} \cap R_{(r)}} p_r(u)$,
- $N_r^{(> a_*)}(v; R_s) := \big\{w \in (O_{r-1} \cap R_s) \setminus \{v\} : a(v, w) > a_*,\ |(L(v, w) \setminus \{v\}) \cap W_{\le r-1}| = 1\big\}$,
- $N_r(z; R_s) := \big\{w \in (O_{r-1} \cap R_s) \setminus \{z\} : |(L(z, w) \setminus \{z\}) \cap W_{\le r-1}| = 1\big\}$,
- $J_1(v, z, R_s; W_r) := \sum_{u \in W_r \setminus \{v, z\},\ a(v, u) > a_*} \sum_{w \in (L(v, u) \setminus \{v, u\}) \cap N_r(z; R_s)} \frac{1}{n Z_{r-1}(w)}$ (same-round newly activated line killed by $z$ via an already-active line),
- $N_{\text{med}}^{\text{fresh}}(z; W_r) := \big|\{z' \in W_r \setminus \{z\} : a(z, z') \le a_*\}\big|$,
- $F_{\text{nc}}(v, z, R_s; W_r) := \sum_{u, z' \in W_r \setminus \{v, z\},\ u \ne z'} A_{u, z'}(v, z, R_s)$ with non-negative matrix entries
  $$
  A_{u, z'}(v, z, R_s) := \mathbf{1}\big\{a(v, u) > a_*,\ a(z, z') > a_*,\ L(v, u) \ne L(z, z')\big\} \sum_{\substack{w \in (L(v, u) \cap L(z, z')) \setminus \{v, u, z, z'\} \\ w \in O_{r-1} \cap R_s}} \frac{1}{n Z_{r-1}(w)},
  $$
  and row/column sums $R_x(W_r) := \sum_{z' \in W_r} A_{x, z'}$, $C_x(W_r) := \sum_{u \in W_r} A_{u, x}$. Extend $A$ by zero whenever either index is $v$ or $z$, or the indices coincide. The same convention excludes undefined directions.
*(All events in $\Gamma_r$ are decreasing in $W_r$. For $F_{\text{nc}}$, flipping any single $I_x : 0 \to 1$ increases $F_{\text{nc}}$ by at most $R_x(W_r) + C_x(W_r) \le 2 n^{-0.4\eta} \ll \frac{1}{2} n^{-\eta/8}(\log n)^2$, while $R_x + C_x$ increases by at most $2 \max A_{u, z'} \le 2 n^{-0.9\eta} \ll n^{-0.4\eta}$; thus $\Gamma_r^{(-1)}$ strictly preserves $\Gamma_r$ under any single $0 \to 1$ flip!)*

**Lemma 4.3a (Conditional Probability of $\Gamma_r^{(-1)}$).** *On the $\mathcal{F}_{r-1}$-measurable event $\{\tau \ge r\}$,*
$$
\Pr\big(W_r \notin \Gamma_r^{(-1)} \;\big|\; \mathcal{F}_{r-1}\big) \le n^{-150}.
$$

*Proof.* Every linear event is a sum of independent non-negative weighted Bernoullis $\{I_w : w \in O_{r-1} \cap R_{(r)}\}$ given $\mathcal{F}_{r-1}$:
1. **Event 1** (all $v \in \mathcal{A}_{r-1}$, $L' \not\ni v$; threshold $n^{\eta/10} - 1$, max weight $1$): $|H(v, L') \cap W_r|$ has mean $\Delta \rho_r H^*(v, L'; r-1, R_{(r)}) \le n^{-\eta/5} \cdot n^{\eta/20} = n^{-0.15\eta} \ll 1$ by **(G1)**, so Chernoff gives failure prob $\le \exp(-\Omega(n^{\eta/10} \log n))$.
2. **Event 2** (all $x \in \mathcal{A}_{r-1}$; max weight $w_{\max, 2} := \frac{8}{\eta} \Delta \rho_r \le \frac{8}{\eta} n^{-\eta/5}$ by **(G3)** with $\psi_{\text{eff}} \ge \eta/4$ for $a \le a_*$ and **(G2)** for $a > a_*$; 1-tightened threshold $t_2 = n^{-\eta/5}(\log n)^2 - w_{\max, 2} \ge \frac{1}{2} n^{-\eta/5}(\log n)^2$): its conditional mean given $\mathcal{F}_{r-1}$ is the strictly off-diagonal sum
   $$
   \sum_{L \ni x} \sum_{\substack{u, w' \in (L \setminus \{x\}) \cap O_{r-1} \cap R_{(r)} \\ u \ne w'}} p_r(u) p_r(w') \le \sum_{\substack{L \ni x \\ a(L) \le a_*}} \big(b_{L,r}\big)^2 + (\Delta \rho_r)^2 \mathcal{Q}_{> a_*}(x; r-1, R_{(r)}, R_{(r)}) = O\big(n^{-2\eta/5} \log n\big).
   $$
   Rescaling by $w_{\max, 2}$ gives mean $\mu_Y = O(n^{-\eta/5} \log n)$ and threshold $t_Y = \frac{\eta}{16} (\log n)^2$, so multiplicative Chernoff yields failure prob $\le (e \mu_Y / t_Y)^{t_Y} \le \exp(-\Omega((\log n)^3))$.
3. **Event 3** (all $v \in \mathcal{A}_{r-1}$, $s \ge s(r)$; max weight $w_{\max, 3} := \frac{8}{\eta}$ by **(G3)** and **(G2)**; 1-tightened threshold $t_3 = (\log n)^2 - \frac{8}{\eta} \ge \frac{1}{2} (\log n)^2$): its conditional mean is the strictly off-diagonal sum
   $$
   \sum_{L \ni v} \sum_{\substack{z' \in (L \setminus \{v\}) \cap O_{r-1} \cap R_{(r)},\ u \in (L \setminus \{v\}) \cap O_{r-1} \cap R_s \\ u \ne z'}} p_r(z') \frac{1}{n Z_{r-1}(u)} = \Delta \rho_r \sum_{\substack{L \ni v \\ a(L) \le a_*}} (\cdots) + \Delta \rho_r \mathcal{Q}_{> a_*}(v; r-1, R_{(r)}, R_s) = O\big(n^{-\eta/5} \log n\big).
   $$
   Chernoff gives failure prob $\le \exp(-\Omega((\log n)^3))$.
4. **Event 4** (max weight $w_{\max, 4} := n^{-\eta/8}$; 1-tightened threshold $t_4 \ge \frac{1}{2} n^{-\eta/8}(\log n)^2$): for every $z' \ne z$, $\beta(v, z, z') := \sum_{w \in (L(z, z') \setminus \{z, z'\}) \cap N_r^{(> a_*)}(v; R_s)} \frac{1}{n Z_{r-1}(w)}$ satisfies: if $a(z, z') > a_*$, $\beta \le n^{-\eta/8}$ by **(G2)**; if $a(z, z') \le a_*$ and $v \notin L(z, z')$, every $w$ gives a unique witness in $H(v, L(z, z')) \cap W_{\le r-1}$, so by **(G1)** there are at most $n^{\eta/10}$ such $w$, giving $\beta \le n^{\eta/10} \cdot n^{-0.9\eta} = n^{-0.8\eta}$; if $v \in L(z, z')$ and $a(z, z') \le a_*$, then $\beta = 0$. For the mean exchange $z^\prime$ and $w$. For each $w\ne z$, the total sampling probability on $L(z,w)$ is $O(\Delta\rho_r)$ by the line bounds after (G4). The old active weight at $v$ is $O(\log n)$. Hence the mean is $O(\Delta \rho_r (\log n)^2) = O(n^{-\eta/5} (\log n)^2) \ll n^{-\eta/8}$. Chernoff gives failure prob $\le \exp(-\Omega((\log n)^3))$.
5. **Event 5 ($J_1$ & $N_{\text{med}}^{\text{fresh}}$)**:
   - For $J_1(v, z, R_s; W_r) = \sum_{u \in W_r \setminus \{v, z\},\ a(v,u) > a_*} \gamma_u$: each $u$ has weight $\gamma_u := \sum_{w \in (L(v, u) \setminus \{v, u\}) \cap N_r(z; R_s)} \frac{1}{n Z_{r-1}(w)} \le n^{-\eta/8}$ by **(G2)** (since $a(v, u) > a_*$). Its conditional mean is at most $\sum_{w \in N_r(z; R_s),\ a(v, w) > a_*} \frac{1}{n Z_{r-1}(w)} b_{L(v,w),r} \le \Delta \rho_r n^{-\eta/8} \sum_{w \in N_r(z; R_s)} \frac{1}{n Z_{r-1}(w)} = O(n^{-13\eta/40} \log n)$ (using **(G2)** and the $O(\log n)$ active neighborhood bound below). Chernoff with 1-tightened threshold $\ge \frac{1}{2} n^{-\eta/8} (\log n)^2$ gives failure prob $\le \exp(-\Omega((\log n)^3))$.
   - For $N_{\text{med}}^{\text{fresh}}(z; W_r)$: mean $\sum_{a(L) \le a_*} b_{L,r} \le O(\Delta \rho_r a_*) = O(n^{0.05\eta})$, so Chernoff with threshold $n^{0.1\eta} - 1$ gives failure prob $\le \exp(-\Omega(n^{0.1\eta}))$.
6. **Event 6 (Quadratic form $F_{\text{nc}}$ & row/column sums $R_x, C_x$)**: For every $u \ne z'$ with $a(v, u) > a_*$ and $a(z, z') > a_*$, the intersection $L(v, u) \cap L(z, z')$ is at most one point $w$, so:
   - Max entry: $E_2 := \max_{u, z'} A_{u, z'} \le n^{-0.9\eta}$.
   - Max row & column sums: for fixed $u$ ($a(v, u) > a_*$), $\sum_{z'} p_r(z') A_{u, z'} \le \big(\sum_{w \in L(v, u) \cap O_{r-1} \cap R_s} \frac{1}{n Z_{r-1}(w)}\big) \cdot \Delta \rho_r n^{-\eta/8} \le n^{-\eta/8} \cdot n^{-\eta/5} n^{-\eta/8} = n^{-0.45\eta} =: E_1$ (by **(G2)** twice!); symmetrically $\sum_u p_r(u) A_{u, z'} \le E_1 = n^{-0.45\eta}$.
   - Total expectation: exchanging sums over $w \in (O_{r-1} \cap R_s) \setminus L(v, z)$ (with $a(v, w) > a_*$, $a(z, w) > a_*$, $u \ne w$) gives
     $$
     E_0 := \sum_{u, z'} p_r(u) p_r(z') A_{u, z'} \le \big(\Delta \rho_r n^{-\eta/8}\big) \cdot \big(\Delta \rho_r \mathcal{Q}_{> a_*}(v; r-1, R_{(r)}, R_s)\big) = O\big(n^{-0.525\eta} \log n\big) \le n^{-0.5\eta}.
     $$
   - For $R_x(W_r)$ and $C_x(W_r)$: each is a sum of independent Bernoullis with max weight $E_2 \le n^{-0.9\eta}$ and mean $\le E_1 = n^{-0.45\eta}$, so Chernoff with threshold $n^{-0.4\eta} - n^{-0.9\eta}$ gives failure prob $\le \exp(-\Omega(n^{0.5\eta}))$.
   - For $F_{\text{nc}}(W_r)$: set constant $m := \lceil 600 / \eta \rceil$. Expanding $\mathbb{E}[F_{\text{nc}}(W_r)^m \mid \mathcal{F}_{r-1}]$ collapses equal vertices of $(u_i, z'_i)_{i=1}^m$ into a loopless multigraph $G$ on $\ell \le 2m$ vertices with $m$ edges. In each connected component $C$ ($\ell_C \ge 2$ vertices, $m_C \ge \ell_C - 1$ edges), bound each of the $m_C - (\ell_C - 1)$ non-tree edges by $E_2 \le n^{-0.9\eta}$, peel the spanning tree leaf-by-leaf bounding each leaf edge by $E_1 = n^{-0.45\eta}$, and bound the final root edge by $E_0 \le n^{-0.5\eta}$. Every single edge contributes at most $\max(E_0, E_1, E_2) = n^{-0.45\eta}$, yielding $\mathbb{E}[F_{\text{nc}}(W_r)^m \mid \mathcal{F}_{r-1}] \le (2m)^{2m} (n^{-0.45\eta})^m$. By Markov's inequality with 1-tightened threshold $t_6 = n^{-\eta/8}(\log n)^2 - 2 n^{-0.4\eta} \ge \frac{1}{2} n^{-0.125\eta}$, failure probability is $\le (4m)^{2m} n^{-0.325 \eta m} \le n^{-190}$.

Union bound over all $O(n^6)$ choices of parameters yields $\Pr(W_r \notin \Gamma_r^{(-1)} \mid \mathcal{F}_{r-1}) \le n^{-150}$. $\square$

Write $\ell=\log n$ when estimating logarithmic costs. The table gives bounds accumulated across all rounds. For the last column we suppress the negligible extension and stopping terms described after Lemma 4.0.

| Centered process | Target deviation $\lambda$ | Max jump $M_{\text{jump}}$ on $\Gamma_r$ | Cumulative $S_{\text{var}}$ (over $R$ rounds) | Variance $V$ | Freedman exponent $\min(\lambda^2/V,\ \lambda/M_{\text{jump}})$ |
|---|---:|---:|---:|---:|---:|
| $\widetilde{\mathcal{Q}}_{r_1, q^*}$ (Prop 4.4 Step 1) | $\frac{1}{2} n^{-\eta/18}$ | $O(n^{-\eta/8}(\log n)^2)$ | $O((\log n)^3)$ | $O(n^{-\eta/8}(\log n)^5)$ | $\Omega(n^{0.013\eta})$ |
| $\widetilde{D}_{q^*}^{(\setminus v)}$ (Prop 4.4 Step 2) | $\frac{1}{2} n^{-\eta/20}$ | $O(n^{-\eta/8}(\log n)^2)$ | $O((\log n)^4)$ | $O(n^{-\eta/8}(\log n)^6)$ | $\Omega(n^{0.024\eta})$ |
| $\mathcal{M}_{q^*}$ (Prop 4.5 Step 3) | $\frac{1}{8} e_{q^*} \mu_{\text{eff}}$ | $6 C_\Phi n^{-0.8\eta}$ | $O(\mu_{\text{eff}} (\log n)^2)$ | $O(n^{-0.55\eta}(\log n)^2 \mu_{\text{eff}}^2)$ | $\Omega(n^{0.24\eta})$ |
| $\mathcal{N}_q$ (Section 4.6) | $n^{3/4}$ | $O((\log n)^2)$ | $O(n (\log n)^2)$ | $O(n (\log n)^4)$ | $\Omega(n^{1/2} / (\log n)^4)$ |

**A common prefix bound for predictable variances.** Fix one eligible history and one order of exposure. Put $P=\{j<\sigma:I_j=1\}$, which belongs to $\Gamma$ by Lemma 4.0, and $\nu_j=\mathbf1_{j\in P}+p_j$. Suppose $B_k$ is a polynomial with nonnegative coefficients in the bits other than $k$, with no repeated variable in any monomial. Then, pathwise for $k<\sigma$,
$$
\mathbb E[B_k(I)\mathbf1_\Gamma\mid I_{<k}]\le B_k(\nu).
$$
Indeed, discard the indicator, retain exposed bits and replace each unexposed bit by its probability using independence. Only after taking this expectation enlarge the exposed set to $P$. This order matters since $P$ can depend on later draws.

Write $\delta=\Delta\rho_r$, $h_w=1/(nZ_{r-1}(w))$, and take all sampling sums over candidates. For each active or future $w$, let $d_{wz}$ indicate a short line $a(w,z)\le A_0$ or a line through $w,z$ with one old witness other than $w$. For $z\ne w$ put $V_{wz}(x)=\sum_{y\in L(w,z)\setminus\{w,z\}}x_y$. Then
$$
\sum_{z\ne w}p_z(d_{wz}+V_{wz}(\nu))=O(\delta\ell^2). \tag{V}
$$
The old active and short contributions follow from the neighborhood bound and the finite number of short directions. For $V$ exchange $z,y$. For $y\in P$, event 2 gives a bound of $n^{-\eta/5}\ell^2\le2\delta\ell^2$. The probability part is a sum over distinct ordered pairs. The small-step square sum and the large-step off-diagonal Q bound give $O(\delta^2\ell)$. Excluding further candidates only decreases these bounds. This estimate will be used with actual weights before taking any uniform maximum jump bound.

**Proposition 4.4 (Closure of (G4)).** *$\sum_{q^*=1}^R \Pr(\text{G4 fails at } q^*,\ \tau \ge q^*) \le O(n^{-10}) = o(1)$.*

*Proof.* Fix $q^* \in \{1, \dots, R\}$, $v \in \mathcal{A}_{q^*}$, and active/future rectangles $R_s, R_{s'}$ ($s, s' \ge s(q^*)$).

1. **Two-horizon concentration of $\mathcal{Q}_{> a_*}^{(q^*)}(v; r_1, R_s, R_{s'})$ for all $0 \le r_1 \le q^* \le R$ (tolerance $n^{-\eta/18}$)**: Fix any $r_1 \in \{1, \dots, R\}$, target horizon $q^* \in \{r_1, \dots, R\}$, $v \in \mathcal{A}_{r_1}$, and $s, s' \ge s(r_1)$. For $t \in \{0, \dots, r_1\}$, define the strictly off-diagonal **two-horizon** product-harmonic observable:
   $$
   \widetilde{\mathcal{Q}}_{r_1, q^*}(v; t) := \sum_{\substack{L \ni v \\ a(L) > a_*}} \sum_{\substack{u \in (L \setminus \{v\}) \cap O_t \cap R_s \\ w \in (L \setminus \{v\}) \cap O_t \cap R_{s'},\ u \ne w}} \frac{\Phi_{r_1}(u; t)\, \Phi_{q^*}(w; t)}{n^2 Z_t(u) Z_t(w)}.
   $$
   At $t = 0$, $\Phi_{r_1}(u; 0) = \Phi_{q^*}(w; 0) \equiv 1$, so $\widetilde{\mathcal{Q}}_{r_1, q^*}(v; 0) = \widehat{\mathcal{Q}}^{\text{disc}}_{> a_*}(v; R_s, R_{s'}) = O(\log n)$ identically. At $t = r_1$, since $\Phi_{r_1}(u; r_1) \equiv 1$ on $O_{r_1}$, $\widetilde{\mathcal{Q}}_{r_1, q^*}(v; r_1) = \mathcal{Q}_{> a_*}^{(q^*)}(v; r_1, R_s, R_{s'})$ identically (and the special case $q^* = r_1$ recovers the unweighted $\mathcal{Q}_{> a_*}(v; r_1, R_s, R_{s'})$). Stop the process at the smallest round $t \in \{1, \dots, r_1\}$ where $\tau < t$ or $|\widetilde{\mathcal{Q}}_{r_1, q^*}(v; t-1) - \widetilde{\mathcal{Q}}_{r_1, q^*}(v; 0)| > n^{-\eta/18}$ (take $r_1+1$ if no test fires, and use strict $t < \tilde{\tau}_{\mathcal{Q}}$ so $\widetilde{\mathcal{Q}}(t-1) = O(\log n)$ deterministically before stopping).
   - **Predictable drift.** Work on $\{t<\tilde\tau_{\mathcal Q}\}$ and fix a pair $u,w$ from the previous sum. For each endpoint, first keep only the short-line harmonic factors with their survival indicators and the active long-line avoidance tests. The old weights are positive. The new weights relative to the old ones are bounded by a constant using $Z_t/Z_{t-1}\ge1/2$ and the bounds on $\Phi$. For a single endpoint distinct lines use disjoint coordinates after removing that endpoint. Active long-line probabilities then cancel their one-step denominators exactly. To compare the joint expectation with the product of marginal expectations we must account for shared coordinates.
     - Short lines ($1 \le a \le A_0$ through $u$ or $w$): at most $8 A_0^2$ lines, contributing drift $O_{A_0, \eta}(e_{t-1} \Delta \rho_t + (\Delta \rho_t)^2)$ by Lemma 3.2; summed over $t = 1, \dots, r_1$ gives $O(n^{-0.14\eta} \log n)$.
     - **Joining line.** Put $L=L(u,w)$, so $a(L)>a_*$. If $L$ has one old witness, the two endpoints must avoid the same candidates of $L\setminus\{u,w\}$. Let $b=\sum_{z\in L\setminus\{u,w\}}p_t(z)$. Relative to two independent copies the excess factor is
       $$
       \prod_{z\in L\setminus\{u,w\}}(1-p_t(z))^{-1}-1\le b/(1-b)\le2b\le2\Delta\rho_t n^{-\eta/8}.
       $$
       Here (G2) gives the last bound. Only the current round appears. On the full line the inverse one-step survival factor would be $\Gamma_{t-1}(L)/\Gamma_t(L)$. The two endpoint bits are accounted for separately. If the line is empty, its double hits are treated below. The accumulated cost is $O(n^{-\eta/8}\log n)$.
     - Other shared blocking/short-line intersections ($z \notin L$): (i) active-active overlaps $z \in N_t^{(> A_0)}(u) \cap N_t^{(> A_0)}(w)$ have size at most $Y(u, w; t-1) \le n^{\eta/2}$ by **(G1)**, contributing $O(n^{\eta/2} p_{\max}) = O(n^{-0.6\eta})$ per round; (ii) short-short and short-active intersections (a short line $L_1 \ni u$ meeting a short line or active long line through $w$, or vice versa) number at most $16 A_0^4 + 8 A_0^2 n^{\eta/10}$ (by **(G1)** $C_{t-1}(w, L_1) \le n^{\eta/10}$), each with sampling probability $\le p_{\max} \le n^{-1.1\eta}$, contributing $O(A_0^2 n^{-\eta})$ per round. Summed over $R$ rounds both give $O(n^{-0.4\eta} \log n)$. To justify the comparison, replace the common off-line bits for the second endpoint by independent copies. Both evaluations agree unless some original or copied bit is one, an event of probability at most twice the sum of the shared sampling probabilities. The uniform relative bound above controls the cost. After this replacement the joining line is the only common block.
     - Self-inclusion ($u \in W_t$ or $w \in W_t$): probability $\le 2 p_{\max} \le 2 n^{-1.1\eta}$ per round, summed over $R$ rounds gives $O(n^{-0.9\eta} \log n)$.
     - Type II kills ($\ge 2$ distinct points of $W_t$ on an inactive line through $u$ or $w$): for $a \le a_*$, $\sum_{a \le a_*} (b_{L,t})^2 = O((\Delta \rho_t)^2 \log n)$; for $a > a_*$, $\sum_{a > a_*} \Pr(X_L \ge 2 \mid \mathcal{F}_{t-1}) \le \frac{1}{2} (\Delta \rho_t)^2 \mathcal{Q}_{> a_*}(u; t-1, R_{(t)}, R_{(t)}) = O((\Delta \rho_t)^2 \log n)$. Summed over $t$, total Type II drift is $O(n^{-\eta/5} (\log n)^2)$.
     - Total cumulative drift over $t = 1, \dots, r_1$: $O(n^{-\eta/8} \log n) \ll \frac{1}{4} n^{-\eta/18}$.
   - **Martingale concentration using Lemmas 4.0 and 4.3a**: On $\{\tau \ge t\}$, note first that for every $z \in O_{t-1} \cap R_{(t)}$ (which automatically satisfies $z \notin W_{\le t-1}$!) and active/future rectangle $R_s$ ($s \ge s(t)$), splitting at $a_*$ yields the exact **$O(\log n)$ active neighborhood weight bound**:
     $$
     \sum_{u \in N_t(z; R_s)} \frac{1}{n Z_{t-1}(u)} \le \sum_{\substack{L \ni z:\ 1 \le a(L) \le a_* \\ |(L \setminus \{z\}) \cap W_{\le t-1}| = 1}} \frac{8}{\eta}\left(\frac{2}{a(L)} + e_{t-1} n^{-\eta/4}\right) + D_{> a_*}(z; t-1, R_s)
     $$
     $$
     \le \frac{16}{\eta} D_{\le a_*}(z; t-1) + \frac{8}{\eta} e_{t-1} n^{-\eta/4} N_{\text{med}}(z; t-1) + D_{> a_*}(z; t-1, R_s) = O(\log n),
     $$
     directly from **(G1)**, **(G3)**, and **(G4)**! Moreover, since $Z_t(x) \ge \frac{1}{2} Z_{t-1}(x)$ on $\{\tau \ge t\}$, each summand of $\widetilde{\mathcal{Q}}_{r_1, q^*}(v; t)$ has denominator bounded below by $\frac{1}{4} n^2 Z_{t-1}(u) Z_{t-1}(w)$. On $\Gamma_t$, flipping $I_z$ ($z \in O_{t-1} \cap R_{(t)}$) affects $\widetilde{\mathcal{Q}}_{r_1, q^*}(v; t)$ by:
     - Active kills ($u \in N_t(z; R_s)$), self-inclusion ($u = z$), and short-line changes ($a(z, u) \le A_0$): total $u$-weight $\sum_u \frac{1}{n Z_{t-1}(u)} = O(\log n)$ (by the bound above and **(G3)**), each $u$ having partner sum along $L(v, u)$ bounded by $n^{-\eta/8}$ (by **(G2)**) and factor $4 C_\Phi^2$, giving deterministic $c_z^{(1)} \le O(n^{-\eta/8} \log n)$.
     - Type II kills ($z, z' \in W_t$ distinct, collinear with $u \notin \{z, z'\}$): on $\Gamma_t$'s third event, $\sum_{z' \in W_t \setminus \{z\}} \sum_{u \in (L(z,z') \setminus \{z,z'\}) \cap O_{t-1} \cap R_s} \frac{1}{n Z_{t-1}(u)} \le (\log n)^2$, times partner sum $n^{-\eta/8}$ and factor $4 C_\Phi^2$ gives $c_z^{(2)}(W_t) \le O(n^{-\eta/8} (\log n)^2)$.
     - For the predictable variance fix an old ordered pair and charge changes at either endpoint $x\in\{u,w\}$. Up to a constant times its old pair weight, an influence is bounded by $\mathbf1_{z=x}+\mathbf1_{z\ne x}(d_{xz}+V_{xz}(I))$, with the second term evaluated only for $z\ne x$. Apply the common prefix bound and (V), adding $p_x\le\delta$ for self-selection. Summing over the old pairs costs $O(\delta\ell^2\widetilde{\mathcal Q}(t-1))=O(\delta\ell^3)$ per round. Thus $S_{\rm var}=O(\ell^3)$ and $V=O(n^{-\eta/8}\ell^5)$.
     - Lemma 4.0 + Freedman with $\lambda = \frac{1}{2} n^{-\eta/18}$ gives $\lambda^2 / V = \Omega(n^{(1/8 - 1/9)\eta} / (\log n)^5) = \Omega(n^{0.013\eta})$ and $\lambda / M_{\text{jump}} = \Omega(n^{0.06\eta})$, hence failure probability $\le \exp(-\Omega(n^{0.013\eta})) + R \cdot n^{-134}$ (which easily survives the extra factor of $R$ in the union bound over all $q^* \in \{r_1, \dots, R\}$!). On the complementary event the maximal centered deviation, the drift and the extension bias sum to less than the barrier. Up to the first external failure the internal stop cannot occur.

2. **Upper tail of $D_{>a_*}(v;q^*,R_s)$.** Fix $v\in\mathcal A_{q^*}$ and $s\ge s(q^*)$. A selected center has degree zero. To handle all other centers without conditioning on future nonselection, define
   $$
   O_r^{(\setminus v)} := \big\{w \in G_n \setminus (W_{\le r} \setminus \{v\}) : \forall L \ni w,\ |(L \setminus \{v\}) \cap W_{\le r}| \le 1\big\}, \qquad \Phi_{q^*}^{(\setminus v)}(w; r) := \prod_{\substack{L \ni w \\ 1 \le a(L) \le A_0}} \tilde{h}_L\big(|(L \setminus \{v, w\}) \cap W_{\le r}|,\, r;\, q^*\big),
   $$
   and define the leave-$v$-out observable:
   $$
   \widetilde{D}_{q^*}^{(\setminus v)}(v; r, R_s) := \sum_{\substack{L \ni v:\ a(L) > a_* \\ |(L \setminus \{v\}) \cap W_{\le r}| = 1}} \sum_{w \in (L \setminus \{v\}) \cap O_r^{(\setminus v)} \cap R_s} \frac{\Phi_{q^*}^{(\setminus v)}(w; r)}{n Z_r(w)}.
   $$
   Stop before the first round $r$ for which $\tau<r$, $v\in W_{\le r-1}$ or
   $$
   \widetilde D^{(\setminus v)}_{q^*}(v;r-1,R_s)-\widehat D^{\rm disc}_{>a_*}(v;r-1,R_s)>n^{-\eta/20}.
   $$
   Denote the stopping index by $\tilde\tau_v$ and set it to $q^*+1$ if no stop occurs. For $r<\tilde\tau_v$, the old open set and harmonic weights coincide with their leave-$v$-out versions, and the observable is $O(\log n)$ by its upper barrier. Its new value ignores $I_v$ since the denominators are predictable. The initial value is zero. When $v\notin W_{\le q^*}$ its terminal value is exactly $D_{>a_*}(v;q^*,R_s)$.

   **One-sided predictable drift.** In this step write $D_r$ for the displayed leave-$v$-out observable and $\widehat D_r$ for the deterministic target. Set $\delta=\Delta\rho_r$ and $H_w=h_w\Phi_{q^*}(w;r-1)$. A partner $w$ contributing after the draw had to be open before it. For such $w$ the line $L=L(v,w)$ is long. All other lines through $w$ use disjoint coordinates outside $L$. Conditional on the draws on $L$, the expected factor from these other lines relative to the old weight is at most $1+C\epsilon_r$, where
   $$
   \epsilon_r=e_{r-1}\delta+\delta^2+p_{\max}.
   $$
   Indeed, discard inactive long-line kills for an upper bound. Active long-line factors cancel, and the finitely many short lines obey Lemma 3.2 with the (G3) error in Proposition 4.5, Step 2. No short line through $w$ contains $v$.

   If $L$ already has one witness, every candidate other than $v,w$ on $L$ must be avoided. The corresponding factors cancel the new denominator on $L$. Ignoring the self-selection loss and keeping the possible inverse factor $(1-p_r(v))^{-1}$ costs at most $1+2p_{\max}$. A saturated line contributes nothing.

   If $L$ has no old witness, a particular new witness $u\notin\{v,w\}$ has probability
   $$
   p_r(u)\prod_{z\in L\setminus\{v,u,w\}}(1-p_r(z))
   $$
   before accounting for self-selection of $w$. These alternatives are disjoint. The product is at most one and differs from one by at most $\delta n^{-\eta/8}$ by (G2). Keeping just $p_r(u)$ gives an upper bound, as does dropping the restriction to previously empty lines in the resulting nonnegative sum over pairs. Hence
   $$
   \mathbb E[D_r\mid\mathcal F_{r-1}]\le(1+C'\epsilon_r)\big(D_{r-1}+\delta\mathcal Q^{(q^*)}_{>a_*}(v;r-1,R_{(r)},R_s)\big).
   $$
   The factor on $u$ in this sum is $p_r(u)=\delta h_u$, while the partner contributes $H_w$. This explains the two horizons in Step 1. The old (G4) estimate, exact at time zero, bounds the creation term above by $\widehat D_r-\widehat D_{r-1}+\delta n^{-\eta/18}$. The accumulated upper drift of $D_r-\widehat D_r$ over any stopped prefix is at most
   $$
   KB n^{-\eta/18}+O\big(\ell\sum_r\epsilon_r\big)=o(n^{-\eta/20}),
   $$
   since $\sum_r\epsilon_r=O(n^{-0.14\eta}+n^{-\eta/5}+n^{-0.9\eta})$. No lower drift estimate is used.

   **Exposure and variance.** Take the candidates outside $v$ as the bit set $A$. Let $T$ consist of old open $w\in R_s\setminus\{v\}$ with $a(v,w)>a_*$. For $w\in T$ let $L_w=L(v,w)$, $B_w$ indicate one old witness on $L_w$, and set
   $$
   U_w=(A\cap L_w)\setminus\{w\},\qquad A_w(x)=\sum_{u\in U_w}x_u.
   $$
   For a flip at $z\in A$ set $J$ equal to the draw with bit $z$ cleared. Up to the factor $4 C_\Phi$, an upper bound on the change is
   $$
   \begin{aligned}
   &\sum_{w\in T:\ z\in U_w}h_w
   +\mathbf1_{z\in T}h_z\min\{1,B_z+A_z(J)\}\\
   &\quad+\sum_{w\in T:\ z\notin L_w} h_w(B_w+A_w(J))(d_{wz}+V_{wz}(J)).
   \end{aligned}
   $$
   The middle term is zero outside $T$. The first term covers all changes on the joining line except self-selection. For the last term the flip cannot affect activation on $L_w$. A change requires both an old or new witness on $L_w$ and an active block, short-line change or fresh second hit on $L(w,z)$. The two lines meet only at $w$, excluded from both sums.

   On $\Gamma_r$, (G2) bounds the first term by $n^{-\eta/8}$ and the second is at most $n^{-0.9\eta}$. Expand the last product as follows.

   - $B_w d_{wz}$ uses the old overlap bound $Y(v,z)$ for two active lines, since any common witness would be the old open point $w$. Each short line through $z$ contributes at most $n^{\eta/10}$ partners by (G1). Their combined weight is $O(n^{-0.4\eta}+A_0^2n^{-0.8\eta})$.
   - $B_w V_{wz}$ is bounded by event 4. The active part of $A_w d_{wz}$ is bounded by $J_1$. For its short-line part use event 1 on each of at most $4A_0^2$ lines through $z$, giving $O(A_0^2 n^{-0.8\eta})$.
   - For $A_w V_{wz}$ the two new witnesses are distinct. If $a(w,z)\le a_*$, events 1 and 5 give at most $n^{0.1\eta}n^{\eta/10}$ pairs of witnesses with a unique intersection, of total weight $O(n^{-0.7\eta})$. Otherwise the contribution is bounded by $F_{\rm nc}$. Coincident lines have already been charged in the first term.

   Thus $M=O(n^{-\eta/8}\ell^2)$. For the conditional variance remove the minimum in the middle term to get a polynomial upper bound. No monomial repeats an index. By the common prefix bound use $\nu$ throughout. We have
   $$
   \sum_{w\in T}h_w(B_w+A_w(\nu))=O(\ell^2).
   $$
   Indeed the three contributions are the old degree $O(\ell)$, event 3 on $P$, and at most $\delta\mathcal Q_{>a_*}=O(\delta\ell)$ from the probability vector. After weighting the flip at $z$ by $p_z$ and summing, the first term costs at most the same $\delta\mathcal Q_{>a_*}$ by exchange of sums. The middle term costs $O(p_{\max}\ell^2)$. For the last term apply (V) for each $w$ to obtain $O(\delta\ell^4)$. Thus $S_{\rm var}=O(\ell^4)$ after summing over rounds and $V=O(n^{-\eta/8}\ell^6)$.

   Lemma 4.0 + Freedman with $\lambda = \frac{1}{2} n^{-\eta/20}$ gives $\lambda^2 / V = \Omega(n^{(1/8 - 1/10)\eta} / (\log n)^6) = \Omega(n^{0.024\eta})$, hence failure probability $\le \exp(-\Omega(n^{0.024\eta})) + R \cdot n^{-134}$. The maximal inequality and the upper drift estimate exclude an upper crossing before the external stop. On $\{\tau\ge q^*,\,v\notin W_{\le q^*}\}$ this gives the required terminal bound. On $\{v\in W_{\le q^*}\}$ the original degree is zero.

3. **One-Sided Compensator Bound $-\log Z_{q^*}(v) \le (\alpha_{\rho(t^{(q^*)})}(v/n) + \frac{\eta}{10}) \log n$**:
   Split $-\log Z_{q^*}(v)$ into three ranges:
   - **Short lines ($1 \le a(L) \le A_0$)**: By Lemma 3.1(2), $-\sum_{1 \le a(L) \le A_0} \log \psi(L, q^*) \le 4 A_0^2 \log(4/\eta) = O_{A_0, \eta}(1)$.
   - **Medium lines ($A_0 < a(L) \le a_*$)**: Using $-\log(1 - p) \le (1 + 2 p_{\max}) p$ and **(G3)** at round $j-1$ (note that if $|(L \setminus \{v\}) \cap W_{\le j-1}| = 1$ and $v \in W_{\le j-1}$, then $|L \cap W_{\le j-1}| = 2$ so $L \cap O_{j-1} = \emptyset$ and the sum is $0$; otherwise $|L \cap W_{\le j-1}| = 1$ so **(G3)** applies with $\psi_{\text{eff}}(L, j-1) = \Gamma_{j-1}(L) \in [1 - \frac{\eta^2}{10^4}, 1]$, and $N_{\text{med}}(v; j-1) \le 30 B n^{\eta/4}$ from **(G1)**):
     $$
     -\log Z_{q^*}^{(A_0, a_*]}(v) \le \left(1 + \frac{\eta^2}{4000}\right) \sum_{j=1}^{q^*} \sum_{\substack{L \ni v:\ A_0 < a(L) \le a_* \\ |(L \setminus \{v\}) \cap W_{\le j-1}| = 1}} \left((1 + e_{j-1}) \Delta \mu_L^{\text{disc}}(j) + 2 e_{j-1} \Delta \rho_j n^{-\eta/4}\right).
     $$
     The floor error is at most $\sum_{j=1}^{q^*} 3 e_{j-1} \Delta \rho_j n^{-\eta/4} \cdot 30 B n^{\eta/4} = O(n^{-0.14\eta}) = o(1)$. For the main sum, let $Y_{L, j-1} := \mathbf{1}\{(L \setminus \{v\}) \cap W_{\le j-1} \ne \emptyset\}$ and $A_{L, j} := \{(L \setminus \{v\}) \cap W_j \ne \emptyset\}$. Since $|(L \setminus \{v\}) \cap W_{\le j-1}| = 1$ can occur *only* after the unique first round $i < j$ in which $Y_{L, i-1} = 0$ and $A_{L, i}$ occurs,
     $$
     S_{\text{med}}(v; q^*) := \sum_{j=1}^{q^*} \sum_{\substack{L \ni v \\ A_0 < a(L) \le a_*}} \mathbf{1}_{|(L \setminus \{v\}) \cap W_{\le j-1}| = 1}\, \Delta \mu_L^{\text{disc}}(j) \le \sum_{i=1}^{q^*-1} \sum_{\substack{L \ni v \\ A_0 < a(L) \le a_*}} \mathbf{1}_{Y_{L, i-1} = 0,\ A_{L, i}} \cdot w_L(i; q^*),
     $$
     where $w_L(i; q^*) := \sum_{j=i+1}^{q^*} \Delta \mu_L^{\text{disc}}(j) \le \frac{2B}{a(L)} \le \frac{2B}{A_0}$. Set $\theta := \frac{\eta A_0}{200 B}$; then $\theta w_L(i; q^*) \le \frac{\eta}{100}$, so $e^{\theta w_L(i; q^*)} - 1 \le (1 + \frac{\eta}{100}) \theta w_L(i; q^*)$. Whenever $Y_{L, i-1} = 0$, we have $|L \cap W_{\le i-1}| \le 1$ (even if $v \in W_{\le i-1}$!), so **(G3)** applies with $\frac{1}{\psi_{\text{eff}}(L, i-1)} \le 1 + \frac{\eta^2}{5000}$. Because $\{A_{L, i} : L \ni v\}$ are **exact conditionally independent** events given $\mathcal{F}_{i-1}$ with $\Pr(A_{L, i} \mid \mathcal{F}_{i-1}) \le (1 + \frac{\eta^2}{4000}) \big((1 + e_{i-1}) \Delta \mu_L^{\text{disc}}(i) + 2 e_{i-1} \Delta \rho_i n^{-\eta/4}\big)$ on $\{\tau \ge i\} \cap \{Y_{L, i-1} = 0\}$, the floor term in the supermartingale exponent uses $w_L(i; q^*) \le \frac{2B}{a(L)}$ to cancel $n^{-\eta/4}$:
     $$
     \sum_{i=1}^{q^*-1} \sum_{\substack{L \ni v \\ A_0 < a(L) \le a_*}} 2 \theta \cdot \frac{2B}{a(L)} \cdot 2 e_{i-1} \Delta \rho_i n^{-\eta/4} \le 8 B \theta e_{q^*} n^{-\eta/4} \Lambda_{q^*} \sum_{a=1}^{a_*} \frac{4 \varphi(a)}{a} \le 64 K B^2 \theta e_{q^*} = O_{K, B, \eta}\!\big(\theta n^{-0.14\eta}\big) = o(1).
     $$
     Multiplying across $i = 1, \dots, q^* - 1$ by the stopped supermartingale theorem gives:
     $$
     \mathbb{E}\!\left[\exp\!\big(\theta S_{\text{med}}(v; q^*)\big) \cdot \mathbf{1}_{\tau \ge q^*}\right] \le \exp\!\left(\left(1 + \frac{\eta}{50}\right) \theta \sum_{\substack{L \ni v \\ A_0 < a(L) \le a_*}} \sum_{i=1}^{q^*-1} \Delta \mu_L^{\text{disc}}(i)\, w_L(i; q^*) + O(\theta n^{-0.14\eta})\right).
     $$
     Since $\sum_{i=1}^{q^*-1} \Delta \mu_L^{\text{disc}}(i) w_L(i; q^*) \le \frac{1}{2} \big(\mu_L^{\text{disc}}(q^*)\big)^2$, Markov's inequality with excess $\lambda := 0.041\eta \log n$ and $A_0 = \lceil 10^5 B / \eta^2 \rceil$ gives failure probability
     $$
     \Pr\left(\tau\ge q^*,\ S_{\rm med}>(1+\eta/50)\tfrac12\sum_{A_0<a(L)\le a_*}(\mu_L^{\rm disc}(q^*))^2+\lambda\right)\le\exp(-\theta\lambda+o(1))\le n^{-20},
     $$
     where the sum runs over lines through $v$ and $\theta\lambda\ge20.5\log n$. Outside this failure event on $\{\tau\ge q^*\}$, the prefactor in the medium charge bound including $1+e_R$ is at most $1+\eta/1000$ for sufficiently large $n$. Its product with $1+\eta/50$ is at most $1+\eta/40$, and its product with $0.041\eta$ is at most $0.042\eta$. By Lemma 3.1(3),
     $$
     -\log Z_{q^*}^{(A_0, a_*]}(v) \le \left(1 + \frac{\eta}{40}\right) \frac{1}{2} \sum_{A_0 < a(L) \le a_*} \big(\mu_L^{\text{disc}}(q^*)\big)^2 + 0.042\eta \log n + O(1) \le \alpha_{\rho(t^{(q^*)})}(v/n) \log a_* + \frac{7 \eta}{100} \log n + O_{K, B}(1).
     $$
   - **Long lines ($a(L) > a_*$)**: By the upper degree estimate at the preceding round on $\{\tau\ge q^*\}$ ($D_{> a_*}(v; j-1, R_{(j)}) \le \widehat{D}^{\text{disc}}_{> a_*}(v; j-1, R_{(j)}) + n^{-\eta/20}$):
     $$
     -\log Z_{q^*}^{(> a_*)}(v) \le (1 + 2 p_{\max}) \sum_{j=1}^{q^*} \Delta \rho_j \cdot D_{> a_*}(v; j-1, R_{(j)}) \le (1 + 2 p_{\max}) \sum_{1 \le i < j \le q^*} \Delta \rho_i \Delta \rho_j \widehat{\mathcal{Q}}^{\text{disc}}_{> a_*}(v; R_{(i)}, R_{(j)}) + O(n^{-\eta/20}).
     $$
     Because dropping $u = w$ only decreases the sum and $\sum_{i < j} c_i c_j \le \frac{1}{2} (\sum_j c_j)^2$,
     $$
     \sum_{1 \le i < j \le q^*} \Delta \rho_i \Delta \rho_j \widehat{\mathcal{Q}}^{\text{disc}}_{> a_*}(v; R_{(i)}, R_{(j)}) \le \frac{1}{2} \sum_{\substack{L \ni v \\ a_*<a(L)\le n}} \big(\mu_L^{\text{disc}}(q^*)\big)^2 = \alpha_{\rho(t^{(q^*)})}(v/n) \log\frac{n}{a_*} + O_{K, B}(1),
     $$
     by Lemma 3.1(3).

   Summing the three regimes yields $-\log Z_{q^*}(v) \le \alpha_{\rho(t^{(q^*)})}(v/n) \log n + \frac{7 \eta}{100} \log n + O_{K, B, A_0, \eta}(1) \le (\alpha_{\rho(t^{(q^*)})}(v/n) + \frac{\eta}{10}) \log n$ for all $n \ge N_0$. Union bound over all $n^2$ vertices, $K^2$ rectangle pairs, and $R$ rounds gives $O(n^{-15})$. $\square$

---

### 4.5 Closure of (G3) via the Exact Product-Harmonic Martingale

**Proposition 4.5 (Closure of (G3)).** *$\sum_{q^*=1}^R \Pr(\text{G3 fails at } q^*,\ \tau \ge q^*) \le O(n^{-120}) = o(1)$.*

*Proof.* Fix any target round $q^* \in \{1, \dots, R\}$, any primitive line $L'$ with $1 \le a(L') \le a_*$, and any active/future rectangle $R_s$ ($s \ge s(q^*)$) with $|L' \cap R_s| \ge 1$. Set $\mu_{\text{eff}} := \max\big(\frac{|L' \cap R_s|}{n},\ n^{-\eta/4}\big) \ge n^{-\eta/4}$. For $q \in \{0, \dots, q^*\}$, define the **coupled leave-$L'$-out open set**
$$
O_q^{(\setminus L')} := \big\{x \in L' \cap R_s : \forall L \ni x \text{ with } L \ne L',\ |(L \setminus \{x\}) \cap W_{\le q}| \le 1\big\},
$$
and the **product-harmonic observable**:
$$
\mathcal{M}_{q^*}(L', R_s; q) := \sum_{x \in O_q^{(\setminus L')}} \frac{1}{n \cdot Z_{q, \setminus L'}(x)} \cdot \Phi_{q^*, \setminus L'}(x; q).
$$
Note that conditioned on $\mathcal{F}_{q-1}$, $Z_{q, \setminus L'}(x)$ is $\mathcal{F}_{q-1}$-measurable, while $O_q^{(\setminus L')}$ and $\Phi_{q^*, \setminus L'}(x; q)$ depend *solely* on $W_q \setminus L'$ (never on $W_q \cap L'$ or $I_x$). Let $\tilde{\tau} \in \{1, \dots, q^*+1\}$ be the predictable stopping time equal to the smallest $q \in \{1, \dots, q^*\}$ where **any** of the following holds: (a) $\tau < q$, (b) $|L' \cap W_{\le q-1}| \ge 2$ (in which case $|L' \cap W_{\le q^*}| \ge 2$, so **(G3)** is vacuously satisfied at $q^*$), or (c) $|\mathcal{M}_{q^*}(L', R_s; q-1) - \mathcal{M}_{q^*}(L', R_s; 0)| > \frac{7}{8} e_{q^*} \mu_{\text{eff}}$ (setting $\tilde{\tau} = q^* + 1$ otherwise). For all $q < \tilde{\tau}$ (strict inequality; $\{q < \tilde{\tau}\} \in \mathcal{F}_{q-1}$!), we have $\tau \ge q$, $|L' \cap W_{\le q-1}| \le 1$, and $\mathcal{M}_{q^*}(L', R_s; q-1) \le 2 \mu_{\text{eff}}$ deterministically.

Observe:
1. **Boundary values**: At $q = 0$, $\mathcal{M}_{q^*}(L', R_s; 0) = \frac{|L' \cap R_s|}{n}$. At $q = q^*$, on $\{\tau\ge q^*\}\cap\{|L' \cap W_{\le q^*}| \le 1\}$, $O_{q^*}^{(\setminus L')}$ and $L' \cap O_{q^*} \cap R_s$ differ by at most $1$ vertex (at most the single point in $L' \cap W_{\le q^*}$, of weight $\le 2n^{-0.9\eta}$). For every $x \in L' \cap O_{q^*} \cap R_s$, $x \notin W_{\le q^*}$, so $\Phi_{q^*, \setminus L'}(x; q^*) \equiv 1$ and $Z_{q^*}(x) / Z_{q^*, \setminus L'}(x) = \psi_{\text{eff}}(L', q^*)(1 + O(n^{-0.9\eta}))$, yielding
   $$
   \mathcal{M}_{q^*}(L', R_s; q^*) = \big(1 + O(n^{-0.9\eta})\big) \psi_{\text{eff}}(L', q^*) \sum_{x \in L' \cap O_{q^*} \cap R_s} \frac{1}{n Z_{q^*}(x)} \pm O(n^{-0.9\eta}).
   $$
2. **One-round predictable drift (on $\{q < \tilde{\tau}\}$)**: Condition on $\mathcal{F}_{q-1}$. Split $O_{q-1}^{(\setminus L')}$ into $x \notin W_{\le q-1}$ and $x \in L' \cap W_{\le q-1}$:
   - **At most one vertex $x_0 \in O_{q-1}^{(\setminus L')} \cap W_{\le q-1}$**: Because $|L' \cap W_{\le q-1}| \le 1$ on $\{q < \tilde{\tau}\}$, there is at most **one** such vertex $x_0$. Since $Z_{q, \setminus L'}(x_0) \ge \frac{1}{2} Z_{q-1, \setminus L'}(x_0) \ge \frac{1}{2} n^{-(1 - 0.9\eta)}$ and $\Phi_{q^*, \setminus L'}(x_0) \le C_\Phi$, the single summand $T_q(x_0)$ satisfies $0 \le T_{q-1}(x_0) \le C_\Phi n^{-0.9\eta}$ and $0 \le \mathbb{E}[T_q(x_0) \mid \mathcal{F}_{q-1}] \le 2 C_\Phi n^{-0.9\eta}$. Thus its one-round drift is at most $3 C_\Phi n^{-0.9\eta}$, which summed across all $R = \Theta(n^{\eta/5})$ rounds contributes at most $O(n^{-0.7\eta}) \ll e_{q^*} \mu_{\text{eff}}$ (since $e_{q^*} \mu_{\text{eff}} \ge n^{-0.40\eta}$)!
   - **All remaining vertices $x \in O_{q-1}^{(\setminus L')} \setminus W_{\le q-1}$**: Every line $L \ni x$ ($L \ne L'$) satisfies $|L \cap W_{\le q-1}| = |(L \setminus \{x\}) \cap W_{\le q-1}| \le 1$, so **every** such line $L$ is strictly unsaturated and **(G3)** applies for steps through $a_*$ and **(G2)** applies above that cutoff. By exact conditional independence across distinct lines $L \ni x$ ($L \ne L'$) in Lemma 3.2:
     - **Active long lines ($a(L) > A_0$, $|(L \setminus \{x\}) \cap W_{\le q-1}| = 1$)**: compensated identically by $Z_{q, \setminus L'}(x) / Z_{q-1, \setminus L'}(x)$ (**zero** drift error!).
     - **Inactive long lines ($a(L) > A_0$, $|(L \setminus \{x\}) \cap W_{\le q-1}| = 0$)**: Type II kill probability $\sum_{a(L) > A_0} \Pr(X_L \ge 2 \mid \mathcal{F}_{q-1}) \le O((\Delta \rho_q)^2 \log n)$ (as in Proposition 4.4 Step 1).
     - **Short lines ($1 \le a(L) \le A_0$, $L \ne L'$)**: By **(G3)** and Lemma 3.1(1), each short line has $|\Delta u_L^{\text{act}}(q) - \Delta u_L(q)| \le e_{q-1} \Delta u_L(q) + \frac{4}{\eta} e_{q-1} \Delta \rho_q n^{-\eta/4} + O_\eta((\Delta \rho_q)^2) + p_{\max}$. Combining the relative errors in Lemma 3.2 over the at most $4 A_0^2$ short lines (using $\sum_{1 \le a(L) \le A_0} \Delta u_L(q) \le \frac{32 A_0}{\eta} \Delta \rho_q$) gives total one-round multiplicative drift error at most
       $$
       C_1(B, \eta)\, e_{q-1} \Delta \rho_q + O_{B, \eta}\!\big((\Delta \rho_q)^2 \log n + \Delta \rho_q n^{-0.39\eta}\big).
       $$
   Set $C_{\text{gron}} := 8 C_1(B, \eta) = O_{B, \eta}(1)$ in $e_q = n^{-0.15\eta} \exp(C_{\text{gron}} \Lambda_q)$. Since $\mathcal{M}_{q^*}(q-1) \le 2 \mu_{\text{eff}}$ on $\{q < \tilde{\tau}\}$ and $\Delta \rho_q = \Lambda_q - \Lambda_{q-1}$, the cumulative predictable drift over $\{q < \tilde{\tau}\}$ is bounded by:
   $$
   \sum_{q=1}^{q^*} \mathbf{1}_{q < \tilde{\tau}} \Big(2 C_1 e_{q-1} (\Lambda_q - \Lambda_{q-1}) + O\big(\Delta \rho_q n^{-0.19\eta}\big)\Big) \mu_{\text{eff}} + O(n^{-0.7\eta}) \le \frac{1}{4} \mu_{\text{eff}} \int_0^{\Lambda_{q^*}} C_{\text{gron}} n^{-0.15\eta} e^{C_{\text{gron}} \lambda}\,d\lambda + O(n^{-0.19\eta}) \mu_{\text{eff}} \le \frac{3}{8} e_{q^*} \mu_{\text{eff}}.
   $$
3. **Martingale concentration using Lemmas 4.0 and 4.3a**: Expose $\{I_w : w \in (O_{q-1} \cap R_{(q)}) \setminus L'\}$ across $q = 1, \dots, q^*$ (stopped strictly before $\tilde{\tau}$, i.e., including only rounds $q < \tilde{\tau}$). Since $Z_{q, \setminus L'}(x) \ge \frac{1}{2} Z_{q-1, \setminus L'}(x)$ on $\{\tau \ge q\}$, each summand of $\mathcal{M}_{q^*}(q)$ has weight at most $\frac{2 C_\Phi}{n Z_{q-1, \setminus L'}(x)}$. For $w \notin L'$ on $\Gamma_q$, flipping $I_w$ changes $\mathcal{M}_{q^*}(q)$ by at most:
   $$
   c_w^{(1)} + c_w^{(2)}(W_q), \quad c_w^{(1)} := 2 C_\Phi \sum_{\substack{x \in O_{q-1}^{(\setminus L')} \\ |(L(w, x) \setminus \{x\}) \cap W_{\le q-1}| = 1 \text{ or } a(w, x) \le A_0}} \frac{1}{n Z_{q-1, \setminus L'}(x)}, \quad c_w^{(2)}(W_q) := 2 C_\Phi \sum_{\substack{x \in O_{q-1}^{(\setminus L')} \\ |(L(w, x) \setminus \{x, w\}) \cap W_q| \ge 1}} \frac{1}{n Z_{q-1, \setminus L'}(x)}.
   $$
   - **Deterministic jump bound on $\Gamma_q$**: By **(G1)** ($C_{q-1}(w, L') \le n^{\eta/10}$), Event 1 of $\Gamma_q$ ($|H(w, L') \cap W_q| \le n^{\eta/10}$), and $4 A_0^2$ short lines, at most $2 n^{\eta/10} + 4 A_0^2$ vertices $x \in L'$ are affected, each of weight $\le 2 C_\Phi n^{-0.9\eta}$, giving $M_{\text{jump}} \le 6 C_\Phi n^{-0.8\eta}$.
   - **Deterministic variance bound $S_{\text{var}}$**:
     - Exchanging sums in $\sum_w p_q(w) c_w^{(1)}$ gives $O(\Delta \rho_q \mu_{\text{eff}} \log n)$, summed over $q = 1, \dots, q^*$ gives $O(\mu_{\text{eff}} \log n)$.
     - For both terms in the influence estimate one can use (V). In detail, for each $x$ in the old leave-line-out set, the first coefficient uses the old witness or short-line indicator $d_{xw}$. The second is bounded by $V_{xw}(I)$. Apply the common prefix bound, which is valid also for the possible selected point $x_0$. Then sum (V) against the old leave-line-out weights. Their sum without the harmonic factors is at most $C_\Phi\mathcal M_{q^*}(q-1)\le 2C_\Phi\mu_{\rm eff}$. This yields $O(\Delta\rho_q\ell^2\mu_{\rm eff})$ per round.
     - Hence across all $q = 1, \dots, q^*$, $S_{\text{var}} \le O(\mu_{\text{eff}} (\log n)^2)$, so $V \le M_{\text{jump}} S_{\text{var}} = O(n^{-0.8\eta} \mu_{\text{eff}} (\log n)^2) \le O(n^{-0.55\eta} (\log n)^2 \mu_{\text{eff}}^2)$.
   - Applying Lemma 4.0 + Freedman with $\lambda = \frac{1}{8} e_{q^*} \mu_{\text{eff}} \ge \frac{1}{8} n^{-0.15\eta} \mu_{\text{eff}}$ gives $\lambda^2 / V = \Omega(n^{0.25\eta} / (\log n)^2)$ and $\lambda / M_{\text{jump}} = \Omega(n^{0.40\eta})$, so failure probability is $\le 2 \exp(-\Omega(n^{0.24\eta})) + R \cdot n^{-134}$.

Outside the exceptional event, the maximal centered fluctuation and drift cost at most $(1/8+3/8)e_{q^*}\mu_{\rm eff}$ plus the negligible extension bias. Thus the stopped process stays within $5e_{q^*}\mu_{\rm eff}/8$ and cannot reach its $7/8$ barrier before an external stop. On $\{\tau\ge q^*,\ |L'\cap W_{\le q^*}|\le1\}$ there is no such stop through the target. Using the terminal relation in Step 1 and $n^{-0.9\eta}=o(e_{q^*}\mu_{\rm eff})$ gives
$$
\left|\sum_{x \in L' \cap O_{q^*} \cap R_s} \frac{1}{n Z_{q^*}(x)} - \frac{|L' \cap R_s|}{n \cdot \psi_{\text{eff}}(L', q^*)}\right| \le \frac{3}{4} \frac{e_{q^*}}{\psi_{\text{eff}}(L', q^*)} \mu_{\text{eff}} < \frac{e_{q^*}}{\psi_{\text{eff}}(L', q^*)} \mu_{\text{eff}}.
$$
Union bound over all $\sum_{a=1}^{a_*} 8 a^2 n = O(n a_*^3) = O(n^{1 + 3\eta/4})$ lines $L'$ ($a(L') \le a_*$), $K$ rectangles, and $R$ rounds gives $O(n^{-120}) = o(1)$. $\square$

---

### 4.6 Proof of the Main Theorem

*Proof of Main Theorem.* By Propositions 4.2, 4.3, 4.4, and 4.5,
$$
\Pr(\tau \le R) = \sum_{q=1}^R \Pr(\tau = q) \le \sum_{q=1}^R \sum_{k=1}^4 \Pr(\text{G}k \text{ fails at } q,\ \tau \ge q) = O(n^{-8}) = o(1).
$$
Hence with probability $1 - o(1)$, $\tau = R + 1$, meaning (G1)–(G4) hold throughout all $R$ rounds.

For the total cardinality $|W_{\le R}| = \sum_{q=1}^R |W_q|$: fix any stage $s \in \{1, \dots, K\}$ and any round $q$ in stage $s$. Define the **global rectangle product-harmonic observable** for $R_s$:
$$
\mathcal{N}_{q}(r) := \sum_{w \in O_r \cap R_s} \frac{1}{n Z_r(w)} \cdot \Phi_{q-1}(w; r) \qquad (r = 0, 1, \dots, q-1),
$$
with predictable stopping time $\tilde{\tau}_q \in \{1, \dots, q\}$ equal to the smallest $r \in \{1, \dots, q-1\}$ where $\tau < r$ or $|\mathcal{N}_q(r-1) - \mathcal{N}_q(0)| > \frac{7}{8} e_{q-1} \mathcal{N}_q(0)$ (setting $\tilde{\tau}_q = q$ otherwise; for all $r < \tilde{\tau}_q$, $\mathcal{N}_q(r-1) \le 2 \mathcal{N}_q(0)$ deterministically).
- At $r = 0$, $\mathcal{N}_q(0) = \frac{|R_s \cap G_n|}{n} = \operatorname{Area}(R_s) \cdot n \pm O(1)$.
- At $r=q-1$ on $\{\tau\ge q\}$, since $\Phi_{q-1}(w; q-1) \equiv 1$ on $O_{q-1}$, $\mathcal{N}_q(q-1) = \sum_{w \in O_{q-1} \cap R_s} \frac{1}{n Z_{q-1}(w)} = \frac{1}{\Delta \rho_q} \mathbb{E}[|W_q| \mid \mathcal{F}_{q-1}]$.
- **Drift over $\{r < \tilde{\tau}_q\}$**: By Lemma 3.2 (exact factorization across all lines $L \ni w$ and $I_w$) and the same calculation as Proposition 4.5 Step 2 (with $\mathcal{N}_q(r-1) \le 2 \mathcal{N}_q(0)$ on $\{r < \tilde{\tau}_q\}$), plus the self-sampling probability $p_r(w) \le n^{-1.1\eta}$ when $R_{(r)} = R_s$ (which contributes at most $O(R n^{-1.1\eta}) = O(n^{-0.9\eta}) \ll e_{q-1}$ across all $R$ rounds), total cumulative drift is $\le \frac{3}{8} e_{q-1} \mathcal{N}_q(0)$.
- **Martingale concentration using Lemmas 4.0 and 4.3a**: Since $Z_r(w) \ge \frac{1}{2} Z_{r-1}(w)$ on $\{\tau \ge r\}$, each summand of $\mathcal{N}_q(r)$ has weight at most $\frac{2 C_\Phi}{n Z_{r-1}(w)}$. On $\Gamma_r$, flipping one $z \in O_{r-1} \cap R_{(r)}$ affects $\mathcal{N}_q(r)$ by active kills ($\sum_{w \in N_r(z; R_s)} \frac{1}{n Z_{r-1}(w)} = O(\log n)$ by the exact $D_{\le a_*} + N_{\text{med}} + D_{> a_*}$ bound in Proposition 4.4 Step 1), short-line changes ($O(A_0^2 / \eta) = O(1)$ by **(G3)**), Type II kills ($\le (\log n)^2$ by Event 3 of $\Gamma_r$), and self-inclusion ($O(n^{-0.9\eta})$). Thus $M=O(\ell^2)$. Use $c_z^{(1)}=M$ and $c_z^{(2)}=0$. On each of the $n$ horizontal lines the current open weight is at most $8/\eta$ by (G3), or zero on a saturated line. Hence $\sum_{r,z}p_r(z)\le8KBn/\eta$ before stopping. We obtain $S_{\rm var}=O(n\ell^2)$ and $V=O(n\ell^4)$. The maximal bound at $\lambda=n^{3/4}=o(e_{q-1}\mathcal N_q(0))$ has failure probability at most $2\exp(-\Omega(n^{1/2}/\ell^4))+Rn^{-134}$. Here each of the finitely many rectangles has fixed positive area.

For each target, the maximal inequality, drift and extension bias keep the stopped observable within $5e_{q-1}\mathcal N_q(0)/8$ of its initial value, outside the stated exceptional event. Thus the internal barrier cannot be reached before the external stop. Take a union bound over targets and intersect with $\{\tau=R+1\}$. Since $O(1)=o(e_{q-1}\mathcal N_q(0))$, the event
$$
\mathcal E_{\rm good}=\{\tau=R+1\}\cap\bigcap_{q=1}^R\left\{|\mathcal N_q(q-1)-n\operatorname{Area}(R_{(q)})|\le e_{q-1}n\operatorname{Area}(R_{(q)})\right\}
$$
has probability $1-o(1)$. On this event each conditional mean satisfies
$$
\mathbb{E}\big[|W_q| \mid \mathcal{F}_{q-1}\big] = \Delta \rho_q \cdot \mathcal{N}_q(q-1) = \big(1 \pm O(e_q)\big) \Delta \rho_q \operatorname{Area}(R_{(q)}) \cdot n.
$$
For a fixed $q$, restrict to the $\mathcal F_{q-1}$-measurable event that $\tau\ge q$ and the displayed estimate for $\mathcal N_q(q-1)$ holds. There the conditional mean is at least $c n^{1-\eta/5}$ for a constant $c>0$ independent of the round. Conditional Chernoff with relative error $1/\log n$ bounds the probability of a deviation on this event by $2\exp(-c n^{1-\eta/5}/(3\log^2 n))$. Sum over the $R$ rounds and add $\Pr(\mathcal E_{\rm good}^c)$. Thus with probability $1-o(1)$, simultaneously for all rounds,
$$
|W_q|=(1+o(1))\Delta\rho_q\operatorname{Area}(R_{(q)})n.
$$
This argument conditions only on the preceding history.

Finally, bound the total conflict deletions $\sum_{q=1}^R |W_q \setminus W'_q|$: on the $\mathcal{F}_{q-1}$-measurable event $\mathcal{E}_{q-1} := \{\tau \ge q\} \cap \{\mathcal{N}_q(q-1) \le 2n\}$ (which contains $\mathcal{E}_{\text{good}}$), for each $w \in O_{q-1} \cap R_{(q)}$, conditioned on $\mathcal{F}_{q-1}$ and $I_w = 1$:
- Type A conflict ($w, w' \in W_q$ on $L$ with $|(L \setminus \{w\}) \cap W_{\le q-1}| = 1$): probability at most $\sum_{w' \in N_q(w; R_{(q)})} p_q(w') = \Delta \rho_q \sum_{w' \in N_q(w; R_{(q)})} \frac{1}{n Z_{q-1}(w')} \le O(\Delta \rho_q \log n) = O(n^{-\eta/5} \log n)$ (by the active neighborhood bound in Proposition 4.4 Step 1).
- Type B conflict ($w, w_1, w_2 \in W_q$ collinear): probability at most $\sum_{L \ni w} \Pr(|(L \setminus \{w\}) \cap W_q| \ge 2 \mid \mathcal{F}_{q-1}) \le O((\Delta \rho_q)^2 \log n) = O(n^{-2\eta/5} \log n)$. Indeed the expected number of unordered pairs of distinct partners is bounded by $(\Delta\rho_q)^2/2$ times the sum of the small-step squared line weights and the large-step off-diagonal pair weight. Both are $O(\log n)$ by §4.2.
Thus $\mathbb{E}[|W_q \setminus W'_q| \mathbf{1}_{\mathcal{E}_{q-1}}] \le O(n^{-\eta/5} \log n) \cdot \mathbb{E}[|W_q| \mathbf{1}_{\mathcal{E}_{q-1}}] \le O(\Delta \rho_q \cdot n^{1 - \eta/5} \log n)$ (since $\mathbb{E}[|W_q| \mid \mathcal{F}_{q-1}] = \Delta \rho_q \mathcal{N}_q(q-1) \le 2 \Delta \rho_q n$ on $\mathcal{E}_{q-1}$!). Summing over $q = 1, \dots, R$ ($\sum \Delta \rho_q \le K B$) gives $\mathbb{E}[\sum_{q=1}^R |W_q \setminus W'_q| \mathbf{1}_{\mathcal{E}_{q-1}}] = O(n^{1 - \eta/5} \log n)$, so by Markov's inequality $\sum_{q=1}^R |W_q \setminus W'_q| \le n^{1 - \eta/6} = o(n)$ w.p. $1 - o(1)$ (since $\Pr(\bigcap_q \mathcal{E}_{q-1}) \ge \Pr(\mathcal{E}_{\text{good}}) = 1 - o(1)$). The Markov contribution is $O(n^{-\eta/30}\log n)=o(1)$.

The total sampled mass is $(144193/96000+o(1))n$. The gap $144193/96000-3003/2000=49/96000$ is positive. Subtracting $o(n)$ deletions and using the deterministic triple exclusion from §3.2 gives, with probability $1-o(1)$,
$$
|S_R| = |W_{\le R}| - \sum_{q=1}^R |W_q \setminus W'_q| = \big(1 - o(1)\big) \left(\sum_{s=1}^K \Delta_s \operatorname{Area}(R_s)\right) n = \big(1 - o(1)\big) \frac{144193}{96000} n = \big(1.5020104\dots - o(1)\big) n.
$$
Thus under (E) the claimed set exists for every sufficiently large integer $n$. $\blacksquare$

---

## Appendix — Verification Artifacts & Reproducibility

The [Lean entry point](lean/Conditional.lean) gives the eventual grid result from (E). The [audit](lean/Audit.lean) prints both the hypothesis and the conclusion. Some intermediate estimates in the formal proof use narrower quantifiers. For example, [Dlong](lean/NibbleCertifiedActiveCountClosure.lean) tests the current rectangle. The paper proves a one-sided estimate for all required future rectangles.

**External computation.** The [GPU verifier](numerics/certify_continuous_gpu_fp64_rigorous.py) reads the [M96 certificate](numerics/certificate_continuous_M96_hw_iv_rigorous.json). The archived run reports 621,753 source leaves, zero failed leaves and a maximum FP32 upper bound of $16710107/16777216$. Its distance below $249/250$ is exactly $17/2097152000$. The three maximizing CSV triples (depth, horizontal index, vertical index) are $(6,267,740)$, $(6,409,507)$ and $(7,353,1471)$. The exact rational cross-check in the GPU script covers the first of these at $K_s=2048$. The separate fine-grid cross-check covers $7\times6=42$ subcells.

**Use of the archive.** The [leaf list](numerics/certificate_leaves_M96_621753.csv.gz) stores a decimal report rounded to twelve places. Rounding can decrease the displayed value. For this archive, rounding each decimal back to the nearest binary32 value recovers a unique value whose twelve-place formatting matches the field, as checked against both adjacent floats by the [archive checker](check_archive.py). Compare that value with the rational threshold. This recovers the recorded scores without checking the underlying integrations. CSV depth $d$ corresponds to Lean depth $d+4$. The required bin counts for depths zero through eight are $(128,256,256,512,512,1024,2048,2048,4096)$.

**Reproduction.** Start with the [input comparison](check_inputs.py), the [archive checker](check_archive.py), and the [build instructions](README.md). The [Python CPU program](numerics/verify_certificate_cpu_independent.py) checks the partition, enforces the prescribed bin counts, and samples numerical bounds by default (covering all three tied maximizing leaves and all depths $0$ through $8$); its full mode requires the option `--all`. The [C implementation](numerics/verify_certificate_cpu_fenv.c) checks exact reflected coverage, prescribed bin counts, and directed-rounding self-tests alongside every parsed row. For this snapshot, all 214 Lean modules were rebuilt from scratch with zero local project cache, and a fresh exhaustive GPU run of [certify_continuous_gpu_fp64_rigorous.py](numerics/certify_continuous_gpu_fp64_rigorous.py) reproduced the 19,655,875-byte uncompressed CSV byte-for-byte with zero failures (plus the pure-Python `Fraction` worst-leaf cross-check). An exhaustive CPU-only (`--all` or C99) rerun over all 621,753 leaves has not been executed for this snapshot.

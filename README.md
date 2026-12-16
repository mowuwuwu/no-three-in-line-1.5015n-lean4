# No three in line on large square grids

[Research manuscript](PAPER.md) · [Lean theorem](lean/Conditional.lean) · [Audit](lean/Audit.lean) · [Numerical certificate](numerics/certificate_continuous_M96_hw_iv_rigorous.json)

This repository presents a computer-assisted argument and a conditional Lean 4 proof. The proposed bound is at least **3003 n / 2000** points with no three collinear in the integer grid from 0 to n − 1 on both axes, for every sufficiently large n.

**The geometric premise remains external.** The Lean theorem takes it as an explicit argument. No external program is authorized to assert a Lean axiom. A reviewer can evaluate the numerical argument separately from the formal implication.

## Verification boundary

| Step | Evidence | Scope |
| --- | --- | --- |
| Inputs | [check_inputs.py](check_inputs.py) | Matches the density rows and wavefront polynomial data, checks the compressed archive digest and regenerates 17 Lean tree files |
| Numerical bound | [GPU code](numerics/certify_continuous_gpu_fp64_rigorous.py) and [stored leaves](numerics/certificate_leaves_M96_621753.csv.gz) | Historical external run reports 621,753 source leaves, zero failures and a largest computed upper bound of 0.9959999918937683 against 0.996 |
| Required hypothesis | [SourceWavefrontBounds](lean/CertificateConcretePrefixAlpha.lean) and [LeafWavefrontBound](lean/CertificatePrefixAlpha.lean) | For every source leaf and every point it covers, both oriented chords at the fixed upper time of that leaf must give alpha at most 249/250 |
| Formal implication | [Assembly](lean/NibbleBadAssemblyFinal.lean) and [grid target](lean/GridDensityTarget.lean) | Given this hypothesis, the eventual grid theorem follows in Lean |

In particular, a bound at each point's own arrival time alone would not justify the rectangle schedule. The numerical argument must cover the entire closed leaf using the fixed Taylor upper endpoint, including the reflected chart. The CSV depth is the Lean depth minus four. The archived decimal column is a rounded report. The verifier's interval arithmetic and its correspondence with the exact Lean definitions are part of the external argument and require separate review.

## Reproduce the checks

From the repository root, use Python 3.11 or later with assertions enabled. The first command checks input correspondence without numerical integration. The second checks partition integrity and a sample of numerical bounds using Python decimal arithmetic. Add `--all` to the second command for a much longer exhaustive run.

```sh
python check_inputs.py
python numerics/verify_certificate_cpu_independent.py
```

For the Lean build, install elan and Git. The project pins Lean 4.36.0 and mathlib in [lean/lakefile.toml](lean/lakefile.toml). Run the following in a fresh shell from the repository root. Limit parallelism on memory-constrained machines.

```sh
cd lean
lake exe cache get
lake build +Conditional
lake env lean -j1 Audit.lean
```

The audit expands the target, prints the premise and checks the theorem's axioms. Expect `propext`, `Classical.choice` and `Quot.sound`. Read the theorem type as well. The geometry argument appears in its type even when the axiom list contains only standard axioms.

For a fresh GPU run, install NumPy and a CUDA-compatible CuPy build on a suitable NVIDIA machine. In the repository root, run the following in a directory where the output names are unused.

```sh
python numerics/certify_continuous_gpu_fp64_rigorous.py
```

The default run reads the archived density and writes `recomputed.csv.gz` and `recomputed.json` in the working directory. Preserve the supplied archive for the input comparison. The [C verifier](numerics/verify_certificate_cpu_fenv.c) includes build instructions for a separate rounding-mode implementation. The two empirical scripts are supplementary experiments.

## Checks performed for this snapshot

The conditional entry point compiled locally against previously built project dependencies. A separate Lean process imported it, printed the expected target with the inequality `3003 * n ≤ 2000 * S.card` and reported the three standard axioms above. The input comparison passed. A clean rebuild of all 212 underlying project modules and fresh exhaustive numerical runs remain untested for this snapshot. The numerical figures in the manuscript come from the archived run.

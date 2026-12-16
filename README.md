# ≥ 1.5015n Points with No Three in Line on Large Grids (Lean 4)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25301629.svg)](https://doi.org/10.5281/zenodo.25301629) · **English** | [简体中文](README_zh.md)

> **Every sufficiently large $n \times n$ grid admits $\ge 1.5015n$ points with no three collinear** — research draft, 214-module conditional Lean 4 proof (Lean 4.36.0) & external numerical certificate.

[Research Manuscript (PAPER.md)](PAPER.md) · [Lean Entry Theorem](lean/Conditional.lean) · [Axiom Audit](lean/Audit.lean) · [Numerical Certificate](numerics/certificate_continuous_M96_hw_iv_rigorous.json)

---

## Overview & Headline Result

The classical **No-Three-in-Line problem** (Dudeney, 1917) asks for the maximum number of points that can be selected from the $n \times n$ integer grid $\{0, \dots, n-1\}^2$ with no three collinear. For five decades, the best known general lower bound has been $(\frac{3}{2} - o(1))n$ (Hall–Jackson–Sudbery–Wild, 1975).

This repository presents a purely probabilistic, computer-assisted construction and conditional Lean 4 formalization establishing the following bound:

> **Main Theorem (Conditional on `SourceWavefrontBounds`).** For every sufficiently large integer $n$, there exists a subset $S \subset \{0, \dots, n-1\}^2$ with no three points collinear such that
> $$|S| \ge \frac{3003}{2000}\,n = 1.5015\,n > \frac{3}{2}\,n.$$

Unlike algebraic hyperbola constructions, the argument applies uniformly to **all sufficiently large $n$** (with no primality or residue-class restrictions).

---

## Proof Architecture

The manuscript ([PAPER.md](PAPER.md)) and Lean codebase are organized into four parts:

1. **Concave L-Wavefront & Certified Density Profile** — A $96 \times 96$ piecewise-constant density $\rho^*$ of total mass $\frac{144193}{96000} \approx 1.5020104$ paired with a degree-6 concave L-wavefront $W_P$ whose directional chord-energy functional satisfies $\sup \alpha \le \frac{249}{250} = 0.996 < 1$ across 621,753 dyadic leaves.
2. **Arithmetic–Geometric Lattice Bounds** — Deterministic bounds on primitive grid lines, off-axis codegrees, divisor sums, and directional shells.
3. **Raw–Open Decoupled Compensated Rödl Nibble** — A multi-round probabilistic nibble with a constant short-line cutoff $A_0$ and inverse-survival compensation that preserves the target density $\rho^*$ while avoiding collinear triples.
4. **Concentration & Assembly** — Self-contained variance-weighted TBDI/Freedman martingale inequalities and supermartingale upper-dominance closing all bad events and yielding $|S| \ge \frac{3003}{2000}n$ for all large $n$.

---

## What Is Formalized in Lean 4 vs. Certified Externally

**The geometric premise remains external.** The Lean 4 formalization proves the entire probabilistic, arithmetic, and asymptotic argument (214 Lean files, no `sorry`, no custom axioms), taking the finite-leaf geometric wavefront bound `SourceWavefrontBounds` as an explicit hypothesis rather than asserting it as an axiom:

```lean
-- lean/Conditional.lean
theorem NoThreeInLine.conditional_target (geometry : SourceWavefrontBounds) :
    ∀ᶠ n : ℕ in atTop, GridDensityTarget.target n
```

where `GridDensityTarget.target n` ([lean/GridDensityTarget.lean](lean/GridDensityTarget.lean)) states the existence of $S \subseteq \{0, \dots, n-1\}^2$ with all triples non-collinear (`det ≠ 0`) and `3003 * n ≤ 2000 * S.card`. A reviewer can inspect the formal implication and the numerical wavefront certificate completely independently.

### Verification Boundary

| Step | Evidence | Scope |
| --- | --- | --- |
| **Input correspondence** | [check_inputs.py](check_inputs.py) | Verifies exact equality between the JSON/CSV certificate and the Lean density matrix (`StaticDensityCertificate.lean`), wavefront polynomial (`CertificateWavefront.lean`), archive SHA-256, and all 17 generated Lean leaf-tree files |
| **External numerical bound** | [GPU certifier](numerics/certify_continuous_gpu_fp64_rigorous.py), [Python CPU verifier](numerics/verify_certificate_cpu_independent.py), [C99 `<fenv.h>` verifier](numerics/verify_certificate_cpu_fenv.c), and [stored leaves](numerics/certificate_leaves_M96_621753.csv.gz) | Archived external run covers all 621,753 source leaves with 0 failures and a maximum computed upper bound of `0.9959999918937683 ≤ 0.996` (`249/250`) |
| **Required Lean hypothesis** | [SourceWavefrontBounds](lean/CertificateConcretePrefixAlpha.lean) & [LeafWavefrontBound](lean/CertificatePrefixAlpha.lean) | For every source leaf and every point it covers, both oriented chords at the fixed upper time of that leaf must satisfy $\alpha \le 249/250$ |
| **Formal Lean implication** | [Conditional.lean](lean/Conditional.lean), [NibbleBadAssemblyFinal.lean](lean/NibbleBadAssemblyFinal.lean), [GridDensityTarget.lean](lean/GridDensityTarget.lean) | Given `SourceWavefrontBounds`, proves `∀ᶠ n, GridDensityTarget.target n` using only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) |

> **Technical note on the numerical premise:** A bound at each point's own arrival time alone would not justify the rectangle schedule. The numerical certificate must cover the entire closed leaf using the fixed Taylor upper endpoint, including the reflected chart. The CSV depth equals the Lean depth minus four, and the archived decimal column is a rounded report. The verifier's interval arithmetic and its correspondence with the exact Lean definitions are part of the external argument and require separate review.

---

## Repository Layout

| Path | Contents |
| --- | --- |
| [PAPER.md](PAPER.md) | Complete mathematical manuscript (definitions, proof architecture, all four parts) |
| [lean/](lean/) | 214 Lean 4.36.0 modules (`Conditional.lean`, `Audit.lean`, nibble/concentration proof, leaf-tree definitions) |
| [numerics/](numerics/) | Directed-rounding FP64 GPU certifier, independent Python `decimal`/`fractions` and ISO C99 `<fenv.h>` CPU verifiers, archived 621,753-leaf certificate, and Lean tree importer |
| [check_inputs.py](check_inputs.py) | Standalone consistency checker linking the archived certificate to the Lean sources |
| [check_archive.py](check_archive.py) | Standalone archive bitmap-coverage, prescribed `Ks`, and FP32 threshold recovery checker |
| [SHA256SUMS](SHA256SUMS) | Checksums for published files |

---

## Reproduce the Checks

### 1. Input correspondence & independent CPU sample check
From the repository root (Python 3.11+ with assertions enabled):

```sh
python check_inputs.py
python check_archive.py
python numerics/verify_certificate_cpu_independent.py
```

The first command verifies input correspondence without numerical integration. The second checks exact $4096 \times 4096$ reflected bitmap coverage, prescribed `Ks` bin counts, and unique binary32 recovery across all 621,753 archived leaves. The third checks partition integrity and a sample of numerical bounds using Python decimal arithmetic (pass `--all` for a much longer exhaustive run).

### 2. Lean 4 build & axiom audit
Install `elan` and Git; the project pins Lean `v4.36.0` and mathlib in [lean/lakefile.toml](lean/lakefile.toml). Limit parallelism on memory-constrained machines:

```sh
cd lean
lake exe cache get
lake build +Conditional
lake env lean -j1 Audit.lean
```

`Audit.lean` prints the full definitions of `GridDensityTarget.target`, `SourceWavefrontBounds`, and `LeafWavefrontBound`, checks `NoThreeInLine.conditional_target`, and prints its axioms (expect only `propext`, `Classical.choice`, and `Quot.sound`; note that `geometry : SourceWavefrontBounds` appears explicitly in the theorem type).

### 3. Recomputing the numerical certificate
On an NVIDIA GPU machine with NumPy and CUDA-compatible CuPy, run from a directory where `recomputed.csv.gz` and `recomputed.json` do not yet exist (preserving the archived CSV for input comparison):

```sh
python numerics/certify_continuous_gpu_fp64_rigorous.py
```

See [verify_certificate_cpu_fenv.c](numerics/verify_certificate_cpu_fenv.c) for build instructions for the independent C99 rounding-mode verifier. The two remaining scripts in `numerics/` (`verify_corner_L_wavefront.py`, `verify_tier1_joint_survival.py`) are supplementary experiments.

---

## Checks Performed for This Snapshot

- **Clean zero-project-cache Lean 4.36.0 rebuild**: All **214 / 214** project `.lean` modules (excluding all local project `.olean` caches and using only upstream pinned `mathlib4`) compiled cleanly from scratch with zero errors (`4631.5 s` serial `-j1`), and a full-source scan confirmed **0 hits** of `sorry`, `axiom`, `admit`, `unsafe`, `partial`, `native_decide`, `bv_decide`, `implemented_by`, or `extern`.
- **Fresh axiom audit (`lean/Audit.lean`)**: Against the freshly compiled `.olean` artifacts, `Audit.lean` confirmed `NoThreeInLine.conditional_target` with target inequality `3003 * n ≤ 2000 * S.card` (conditional explicitly on `SourceWavefrontBounds`) and reported only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Fresh exhaustive GPU FP64 certification (`numerics/certify_continuous_gpu_fp64_rigorous.py`)**: Executed cleanly on an NVIDIA GeForce RTX 3060 Laptop GPU (`63.20 s` for all **621,753** source leaves, `0` failures; `135.30 s` for the pure-Python `Fraction` exact cross-check on the worst leaf `(6, 267, 740)` giving `0.995996082001 ≤ 0.995999991894 ≤ 0.996`; `206.03 s` total). The freshly recomputed 19,655,875-byte uncompressed CSV matched `numerics/certificate_leaves_M96_621753.csv.gz` **byte-for-byte** (SHA-256 `b46eb6f5cb8b921d7931313f40b0d4e142152f6ee5cc25265661e313c54be5c7`).
- **Independent CPU Decimal-IV check (`numerics/verify_certificate_cpu_independent.py`)**: Default run (`--top 3 --sample 9`, `125.66 s`) verified the full 621,753-leaf partition plus all **3 tied maximizing leaves** and all depths `0..8` (`12 / 12` passed `≤ 0.996`, `max_cpu_dec_iv = 0.995996290`), and both CPU verifiers were hardened to reject malformed rows, empty/truncated CSVs, incomplete coverage, and invalid `Ks` values.
- **Input & archive integrity**: `python check_inputs.py` and `python check_archive.py` passed (confirming exact $4096 \times 4096$ reflected coverage and unique FP32 recovery across all 621,753 leaves, maximum `16710107/16777216`, margin `17/2097152000` below `249/250`).
- **Remaining verification boundary**: An exhaustive CPU-only (`--all` or C99 `<fenv.h>`) rerun over all 621,753 leaves has not been executed for this snapshot, and `SourceWavefrontBounds` remains an external geometric hypothesis passed explicitly to Lean.

---

## License & Citation

- **Code & verification artifacts** (`lean/`, `numerics/`, `check_inputs.py`, `check_archive.py`): licensed under the **Apache License 2.0** ([LICENSE](LICENSE)).
- **Research manuscript** ([PAPER.md](PAPER.md)): Copyright © 2026 Kuan Tang, All Rights Reserved ([LICENSE-MANUSCRIPT.txt](LICENSE-MANUSCRIPT.txt)); open for scholarly reading, citation, and verbatim archival for review.
- **Citation**: Use GitHub's **"Cite this repository"** sidebar button (powered by [CITATION.cff](CITATION.cff)), or cite the Zenodo archival release at [`10.5281/zenodo.25301629`](https://doi.org/10.5281/zenodo.25301629).

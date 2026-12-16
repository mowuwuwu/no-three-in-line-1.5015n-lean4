# 大网格无三点共线问题的 ≥ 1.5015n 下界（论文与 Lean 4 证明）

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25301629.svg)](https://doi.org/10.5281/zenodo.25301629) · [English](README.md) | **简体中文**

> **证明任意充分大的 $n \times n$ 网格至少存在 $1.5015n$ 个三点不共线的点** —— 研究论文草稿、214 模块条件 Lean 4 证明（Lean 4.36.0）与外部数值证书。

[研究论文（PAPER.md）](PAPER.md) · [Lean 主定理入口](lean/Conditional.lean) · [公理审计脚本](lean/Audit.lean) · [数值证书 JSON](numerics/certificate_continuous_M96_hw_iv_rigorous.json)

---

## 项目简介与核心结果

经典的**无三点共线问题（No-Three-in-Line Problem，Dudeney 1917）**研究的是：在 $n \times n$ 整点网格 $\{0, \dots, n-1\}^2$ 中，最多能选出多少个点，使得任意三点不共线。近五十年来，已知最好的一般下界一直停留在 $(\frac{3}{2} - o(1))n$（Hall–Jackson–Sudbery–Wild，1975）。

本仓库提出了一套**纯概率、计算机辅助的构造方案及条件 Lean 4 形式化证明**，给出如下下界：

> **主定理（以 `SourceWavefrontBounds` 为显式前提）：** 对所有充分大的正整数 $n$，存在子集 $S \subset \{0, \dots, n-1\}^2$，满足任意三点不共线，且
> $$|S| \ge \frac{3003}{2000}\,n = 1.5015\,n > \frac{3}{2}\,n.$$

与基于有限域双曲线的代数构造不同，本证明统一适用于**所有充分大的整数 $n$**（无需素数或同余类限制）。

---

## 证明架构（四大部分）

论文（[PAPER.md](PAPER.md)）与 Lean 代码库均按以下四个部分组织：

1. **凹 L-波前与认证密度分布** —— 构造一个 $96 \times 96$ 分片常数密度 $\rho^*$（总质量 $\frac{144193}{96000} \approx 1.5020104$）并配以 6 次凹 L-波前函数 $W_P$，使其定向弦能量泛函在 621,753 片二进叶上满足 $\sup \alpha \le \frac{249}{250} = 0.996 < 1$。
2. **算术–几何格点界** —— 对本原格线、离轴共度（off-axis codegree）、除数和与方向壳层给出确定性组合估计。
3. **Raw–Open 解耦补偿 Rödl Nibble** —— 设计带常数短线截断 $A_0$ 和逆存活率补偿的多轮概率抽样过程，在规避三点共线的同时保持目标密度 $\rho^*$。
4. **集中不等式与终局汇总** —— 建立自包含的方差加权 TBDI / Freedman 鞅不等式与上鞅支配体系，依次闭合所有坏事件，最终推得对所有充分大 $n$ 均有 $|S| \ge \frac{3003}{2000}n$。

---

## Lean 4 形式化范围 vs. 外部数值证书

**几何前提目前仍由外部数值证书提供。** Lean 4 形式化部分完整证明了整个概率 nibble、算术几何、鞅集中与渐近汇总推理（共 214 个 `.lean` 文件，零 `sorry`，零自定义公理），并将有限叶几何波前界 `SourceWavefrontBounds` 作为**显式定理参数**传入，而非声明为 Lean 公理：

```lean
-- lean/Conditional.lean
theorem NoThreeInLine.conditional_target (geometry : SourceWavefrontBounds) :
    ∀ᶠ n : ℕ in atTop, GridDensityTarget.target n
```

其中 `GridDensityTarget.target n`（[lean/GridDensityTarget.lean](lean/GridDensityTarget.lean)）精确表述为：存在 $S \subseteq \{0, \dots, n-1\}^2$，任意互异三点行列式 `det ≠ 0`，且 `3003 * n ≤ 2000 * S.card`。审稿人可以完全独立地分别评估 Lean 形式化推演和外部数值波前论证。

### 验证边界一览

| 环节 | 依据文件 | 覆盖范围与说明 |
| --- | --- | --- |
| **输入一致性检查** | [check_inputs.py](check_inputs.py) | 核对 JSON/CSV 证书与 Lean 密度矩阵（`StaticDensityCertificate.lean`）、波前多项式（`CertificateWavefront.lean`）、压缩包 SHA-256 及全部 17 个自动生成的 Lean 叶树源码逐字一致 |
| **外部数值界** | [GPU 认证脚本](numerics/certify_continuous_gpu_fp64_rigorous.py)、[Python CPU 验证器](numerics/verify_certificate_cpu_independent.py)、[C99 `<fenv.h>` 验证器](numerics/verify_certificate_cpu_fenv.c)、[存档叶表](numerics/certificate_leaves_M96_621753.csv.gz) | 归档的历史外部运行覆盖全部 621,753 片源叶，失败叶数 0，计算所得最大上界为 `0.9959999918937683 ≤ 0.996`（即 `249/250`） |
| **Lean 所需前置假设** | [SourceWavefrontBounds](lean/CertificateConcretePrefixAlpha.lean) 与 [LeafWavefrontBound](lean/CertificatePrefixAlpha.lean) | 对每一片源叶及其覆盖的每一个点，在该叶固定的上端时刻下，两条定向弦对应的 $\alpha$ 均不超过 `249/250` |
| **Lean 形式化蕴含** | [Conditional.lean](lean/Conditional.lean)、[NibbleBadAssemblyFinal.lean](lean/NibbleBadAssemblyFinal.lean)、[GridDensityTarget.lean](lean/GridDensityTarget.lean) | 在给定 `SourceWavefrontBounds` 的前提下，仅用 Lean 标准公理（`propext`、`Classical.choice`、`Quot.sound`）证明 `∀ᶠ n, GridDensityTarget.target n` |

> **关于数值前提的技术说明：** 仅在每个点各自的到达时刻成立的上界并不足以支撑矩形轮次调度；数值论证必须使用固定的泰勒上端点覆盖整片闭叶（包含反射坐标图）。CSV 中的深度等于 Lean 深度减 4；归档文件里的十进制列为舍入后的报告值。验证器的区间算术实现及其与 Lean 精确定义之间的对应关系属于外部论证的一部分，需要独立审查。

---

## 仓库目录结构

| 路径 | 内容说明 |
| --- | --- |
| [PAPER.md](PAPER.md) | 完整数学论文草稿（定义、证明架构与全部四部分正文） |
| [lean/](lean/) | 214 个 Lean 4.36.0 源码模块（入口 `Conditional.lean`、公理审计 `Audit.lean`、Rödl nibble / 鞅集中证明与叶树定义） |
| [numerics/](numerics/) | 定向舍入 FP64 GPU 认证代码、独立 Python `decimal`/`fractions` 与 ISO C99 `<fenv.h>` CPU 验证器、621,753 片源叶归档及 Lean 叶树导入脚本 |
| [check_inputs.py](check_inputs.py) | 独立一致性核验脚本，检查外部证书与 Lean 源码是否严格匹配 |
| [check_archive.py](check_archive.py) | 独立归档位图覆盖、分档 `Ks` 与 FP32 阈值恢复校验脚本 |
| [SHA256SUMS](SHA256SUMS) | 发布文件的 SHA-256 校验和 |

---

## 如何复现验证

### 1. 输入一致性核对与独立 CPU 抽样验证
在仓库根目录运行（需 Python 3.11+，保持断言开启）：

```sh
python check_inputs.py
python check_archive.py
python numerics/verify_certificate_cpu_independent.py
```

第一条命令不执行数值积分，快速核对所有输入数据与 Lean 源码的一致性；第二条命令逐行用 $4096 \times 4096$ 位图核对全部 621,753 片归档源叶的反射精确覆盖、规定分档 `Ks` 与唯一 FP32 值恢复；第三条命令使用 Python `decimal` 算术验证分片完整性并抽检数值上界（加 `--all` 可运行完整全量检查，耗时较长）。

### 2. Lean 4 编译与公理审计
安装 `elan` 与 Git（项目在 [lean/lakefile.toml](lean/lakefile.toml) 中固定了 Lean `v4.36.0` 与对应 mathlib）。内存有限的机器请限制并行度：

```sh
cd lean
lake exe cache get
lake build +Conditional
lake env lean -j1 Audit.lean
```

`Audit.lean` 会打印 `GridDensityTarget.target`、`SourceWavefrontBounds` 与 `LeafWavefrontBound` 的完整定义，检查 `NoThreeInLine.conditional_target` 的类型并输出其公理依赖（预期仅有 `propext`、`Classical.choice`、`Quot.sound`；注意 `geometry : SourceWavefrontBounds` 显式出现在定理类型签名中）。

### 3. 重算外部数值证书
在配备 NVIDIA GPU（已安装 NumPy 和对应 CUDA 版本的 CuPy）的机器上，在一个不存在 `recomputed.csv.gz` / `recomputed.json` 的目录中运行（以保留原归档用于一致性比对）：

```sh
python numerics/certify_continuous_gpu_fp64_rigorous.py
```

独立的 C99 舍入模式验证器构建说明见 [verify_certificate_cpu_fenv.c](numerics/verify_certificate_cpu_fenv.c) 文件头部；`numerics/` 中其余两个脚本（`verify_corner_L_wavefront.py`, `verify_tier1_joint_survival.py`）为辅助实验脚本。

---

## 本快照已执行的检查

- **Lean 4.36.0 全量零项目缓存重编通过**：全部 **214 / 214** 个项目 `.lean` 模块（严格排除所有本地项目 `.olean` 缓存、仅依赖固定版本的上游 `mathlib4`）均从零串行（`-j1`）编译通过（总耗时 `4631.5 秒`，零报错）；全库源码扫描确认 `sorry`、`axiom`、`admit`、`unsafe`、`partial`、`native_decide`、`bv_decide`、`implemented_by`、`extern` 均为 **0 命中**；
- **零缓存产物公理审计（`lean/Audit.lean`）**：基于本次全新编译的 `.olean` 产物，独立运行 `Audit.lean` 确认主定理 `NoThreeInLine.conditional_target` 给出目标不等式 `3003 * n ≤ 2000 * S.card`（以 `SourceWavefrontBounds` 为显式参数），公理列表仅含三条标准公理（`propext`、`Classical.choice`、`Quot.sound`）；
- **外部 GPU FP64 全量重算复现通过（`numerics/certify_continuous_gpu_fp64_rigorous.py`）**：在 NVIDIA GeForce RTX 3060 Laptop GPU 上独立完整重跑全部 **621,753** 片源叶（耗时 `63.20 秒`，失败 `0`；最紧叶 `(6, 267, 740)` 纯 Python `Fraction` 精确交叉复核耗时 `135.30 秒`，得 `0.995996082001 ≤ 0.995999991894 ≤ 0.996`；总耗时 `206.03 秒`）；新生成的 19,655,875 字节未压缩 CSV 与存档 `numerics/certificate_leaves_M96_621753.csv.gz` **逐字节完全一致**（SHA-256：`b46eb6f5cb8b921d7931313f40b0d4e142152f6ee5cc25265661e313c54be5c7`）；
- **独立 CPU 十进制区间复核（`numerics/verify_certificate_cpu_independent.py`）**：默认模式（`--top 3 --sample 9`，耗时 `125.66 秒`）通过全部 621,753 片分区校验及**全部 3 片并列最紧叶 + 全部 0–8 深度**共 12 片源叶的 28 位十进制定向舍入复核（`12 / 12` 均 `≤ 0.996`，最大 `0.995996290`），且已加固 Python / C99 两版 CPU 验证器以拒绝异常行、空表/截断、不完整覆盖与非法 `Ks` 参数；
- **输入与归档完整性**：`python check_inputs.py` 与 `python check_archive.py` 均运行通过（确认全部 621,753 片源叶在 $4096 \times 4096$ 反射网格上无重叠无遗漏覆盖、恢复最大 FP32 上界 `16710107/16777216`，距离 `249/250` 余量 `17/2097152000`）；
- **剩余验证边界**：仅使用纯 CPU（`--all` 或 C99 `<fenv.h>`）对全部 621,753 片源叶的穷举重跑尚未针对本快照执行，且 `SourceWavefrontBounds` 仍作为显式外部几何假设传入 Lean。

---

## 许可与引用

- **Lean 形式化代码与数值验证脚本**（`lean/`、`numerics/`、`check_inputs.py`、`check_archive.py`）：采用 **Apache License 2.0** 协议（见 [LICENSE](LICENSE)）。
- **研究论文草稿**（[PAPER.md](PAPER.md)）：Copyright © 2026 Kuan Tang，保留全部版权（见 [LICENSE-MANUSCRIPT.txt](LICENSE-MANUSCRIPT.txt)），开放学术阅读、引用与审校存档。
- **引用方式**：可直接点击 GitHub 右侧栏 **“Cite this repository”** 获取标准 BibTeX / APA 引用（元数据见 [CITATION.cff](CITATION.cff)），或直接引用 Zenodo 永久归档 DOI：[`10.5281/zenodo.25301629`](https://doi.org/10.5281/zenodo.25301629)。

中文 | [English](README.md)

# 具有二次漂移的粗糙对数正态随机波动率模型鞅性必要条件猜想的证明

[![GitHub Actions Workflow Status](https://img.shields.io/github/actions/workflow/status/HYwooo/rough-logsv-conjecture45/lean.yml?style=flat-square&logo=github)](https://github.com/HYwooo/rough-logsv-conjecture45/actions/workflows/lean.yml)

**作者：** Huayang WU（独立研究者）与 Wei WANG（澳门大学）

**英文版：** [`README.md`](README.md)

**论文 PDF：** [`paper/RoughLogSV_Conjecture45.pdf`](paper/RoughLogSV_Conjecture45.pdf)（[中文版 PDF](paper/RoughLogSV_Conjecture45_zh.pdf)）

**Typst 源码：** [`paper/rough_logsv_conjecture_4_5.typ`](paper/rough_logsv_conjecture_4_5.typ) 与 [`paper/bibliography.bib`](paper/bibliography.bib)

**Lean 4 形式化范围：** [`RoughLogSVConjecture45.lean`](RoughLogSVConjecture45.lean) 及配套模块（Lean `v4.36.0`、Mathlib `v4.36.0`、MathFinLib `d8ce8e5`，无 `sorry`）形式化了确定性实分析界、随机微积分归约，以及具体分数模型在两个区间 `H < 1/2` 与 `H = 1/2` 下的 Conjecture 4.5（`RoughLogSVSingularFinal.conjecture_4_5_all`）；这些结论都建立在模型的常设假设——连续非负 Volterra 解存在——之上。不再保留 `RoughVolterraBridge` 或额外的随机微积分假设。一般完全单调核定理也在同样的连续全局非负解假设下陈述，并且仍以抽象接口 `GeneralVolterraMartingaleInterface` 为条件。可选目标 [`RoughLogSVContinuity`](RoughLogSVContinuity/README.md)（由 Wei Wang 贡献）针对非零完全单调核证明了连续解判据，并给出显式反例说明对数条件并不充分。

## 概述

本仓库包含论文手稿与 Lean 4 形式化，解决了 Sepp 和 Rakhmonov (2026, `arXiv:2611.32791`) 的 **Conjecture 4.5**，将其与经典扩散端点 $`H = 1/2`$（Sepp 和 Rakhmonov, 2023, Theorem 3.7）统一；并借助 Gripenberg–Londen–Staffans (1990) 的第一类预解测度，把必要性论证推广到**一般完全单调 Volterra 核** $`K \in L^2([0, T])`$。这些结论适用于存在连续全局非负解的模型（这是贯穿全文的常设假设）。

在定价测度 $`\mathbb{Q}`$ 下，采用分数 Riemann–Liouville 核 $`K(t) = t^{H - 1/2}/\Gamma(H + 1/2)`$（$`H \in (0, 1/2]`$），或更一般地采用非平凡完全单调核 $`K \in L^2_{\mathrm{loc}}([0, \infty))`$，并假设连续全局非负解存在时，远期价格 $`S_t`$ 与瞬时波动率 $`\sigma_t`$ 满足：

$$
\frac{\mathrm{d}S_t}{S_t} = \sigma_t\,\mathrm{d}W_t^{(0)}, \qquad \sigma_t = \sigma_0 + \int_0^t K(t-s)\Big[(\kappa_1 + \kappa_2 \sigma_s)(\theta - \sigma_s)\,\mathrm{d}s + \beta \sigma_s\,\mathrm{d}W_s^{(0)} + \epsilon \sigma_s\,\mathrm{d}W_s^{(1)}\Big].
$$

- **Theorem 1（分数情形下的统一下鞅必要性）：** 假设模型存在连续全局非负解 $`(S, \sigma)`$；对任意 $`H \in (0, 1/2]`$、初始远期价格 $`S_0 > 0`$（模型假设）、$`\sigma_0 > 0`$、$`\theta > 0`$、$`\kappa_1 \ge 0`$、$`\kappa_2 \ge 0`$、$`\epsilon \ge 0`$ 以及 $`\beta \in \mathbb{R}`$（因此 $`c_0 = \kappa_1 \theta \ge 0`$），若 $`\beta > \kappa_2`$，则对每个 $`T > 0`$ 都有 $`\mathbb{E}_{\mathbb{Q}}[S_T] < S_0`$（无需严格正性或 $`L\log L`$ 假设；Remark 中指出，通过缩小 $`t \in (0, T]`$，证明也可推广到 $`\sigma_0 = 0, c_0 > 0`$ 以及 $`c_0 < 0`$ 的情形）。
- **Corollary 2（分数情形下的精确鞅边界）：** 结合 Sepp 和 Rakhmonov (2026, Theorem 4.3；其中 $`\epsilon = 0`$ 的情形由 Theorem 2.2 覆盖，$`H = 1/2`$ 的情形由 Sepp 和 Rakhmonov 2023, Theorem 3.7 覆盖），$`S`$ 在 $`[0, T]`$ 上是真正的 $`\mathbb{Q}`$-鞅，当且仅当 $`\kappa_2 \ge \beta`$。
- **Theorem 3（推广到一般完全单调核）：** 对每个 $`T > 0`$，设 $`K \in L^2([0, T])`$ 完全单调且不恒为零（因此由 Gripenberg–Londen–Staffans 1990, Theorem 5.5.4，存在唯一的非负 Radon 第一类预解测度 $`L`$，且 $`L([0, T]) < \infty`$）。假设核为 $`K`$ 的模型存在连续全局非负解 $`(S, \sigma)`$，并满足 $`S_0 > 0`$、$`\sigma_0 > 0`$、$`\theta > 0`$、$`\kappa_1, \kappa_2, \epsilon \ge 0`$ 以及 $`\beta > \kappa_2`$（因此 $`c_0 = \kappa_1\theta \ge 0`$）。则 $`\mathbb{E}_{\mathbb{Q}}[S_T] < S_0`$，其中显式预解权重为 $`W_2(s) = 2\int_{[0, T-s]}(T-s-r)\,L(\mathrm{d}r)`$，$`I_0(T) = \int_0^T W_2(s)\,\mathrm{d}s \ge (T^2/8)L([0, T/2]) > 0`$，$`B(\delta) \le 2L([0, T])/\delta`$，且 $`\mathrm{Tail}(\delta) \le (2L([0, \delta])^2 / q)\delta`$。
- **Corollary 4 与 Examples 1–3：** 在 Theorem 3 的相同连续全局非负解假设与参数范围内，覆盖任意非零完全单调核 $`K \in L^2_{\mathrm{loc}}(\mathbb{R}_+)`$（对每个 $`T > 0`$），并给出**缓变幂律（Gamma）核** $`K_{\alpha,\eta}(t) = e^{-\eta t} t^{\alpha-1}/\Gamma(\alpha)`$、**有限多因子马尔可夫与无穷指数混合**以及**平移幂律**核 $`(t + \varepsilon)^{\alpha - 1}`$ 的闭式 $`L`$ 与 $`(W_2, I_0, L([0, T]))`$。

连续全局非负解假设是这些一般核结论的一部分：仅凭 $`K \in L^2_{\mathrm{loc}}`$ 不能保证连续解存在（见下文的连续性判据）。

## 证明结构

1. **计价单位测度归约：** 假设 $`\mathbb{E}_{\mathbb{Q}}[S_T] = S_0`$，则通过 $`\mathrm{d}\hat{\mathbb{Q}}/\mathrm{d}\mathbb{Q}\vert_{\mathcal{F}_T} = S_T/S_0`$ 定义 $`\hat{\mathbb{Q}} \sim \mathbb{Q}`$，把二次漂移翻转为 $`+q \hat{\sigma}_s^2`$，其中 $`q := \beta - \kappa_2 > 0`$。
2. **常漂移 Cameron–Martin 倾斜：** 用 $`\exp(M \hat{B}_T - \frac{1}{2}M^2 T)`$ 倾斜后，线性漂移在 $`[0, T]`$ 上变为 $`c_1 \mapsto A_M := c_1 + \vartheta M \to +\infty`$。
3. **第一类预解与二次检验函数：** 对整数 $`n > \sigma_0`$，用 $`\tau_n := \inf\{t \in [0, T] : \hat{\sigma}_t \ge n\} \wedge T`$ 局部化，并把停时过程 $`Z^{\tau_n}`$ 分解为漂移部分和鞅部分，可使停时系数在 $`[0, \tau_n]`$ 上有界：停时鞅具有有界的二次变差密度 $`\theta_{\mathrm{alt}}^2 \hat{\sigma}_s^2 \mathbf{1}_{[0, \tau_n]}(s)`$，因此由 Abi Jaber–Larsson–Pulido (2019, Lemma 2.1) 结合几乎处处成立的 $`K * L = 1`$，得到 $`(L * (K * \mathrm{d}M^{(n)}))_t = M^{(n)}_t`$；确定性 Fubini（由 $`K \in L^2([0, T])`$、$`L([0, T]) < \infty`$ 与有界停时漂移保证）给出 $`(L * (K * \mathrm{d}D^{(n)}))_t = D^{(n)}_t`$。取 $`X^{(n)} = K * \mathrm{d}Z^{\tau_n}`$ 的联合可测版本，在 $`\Omega \times [0, T]`$ 上使用 Tonelli 定理，并利用与有限测度卷积保持 Lebesgue 零测集这一事实，可将恒等式从 $`\{\tau_n = T\}`$（随 $`n > \sigma_0`$ 穷尽全空间）转移到 Lebesgue 几乎处处的 $`t`$；再结合样本轨道连续性与控制收敛定理，得到几乎必然对所有 $`t \in [0, T]`$ 同时成立 $`Z_t = (L * (\hat{\sigma} - \sigma_0))_t`$。（这里没有使用 ALP Lemma 2.6：停时之后，系数 $`\mathbf{1}_{[0, \tau_n]} b`$ 与 $`\mathbf{1}_{[0, \tau_n]} \sigma`$ 仅有界且可料，并不连续。）以 $`\varphi(u) = (T - u)^2`$ 检验 $`\mathrm{d}Z_u`$，得到对所有 $`H \in (0, 1/2]`$ 统一的恒等式。
4. **Doléans–Dade 上鞅与边界层分割：** 取 $`\lambda = q/(\vartheta^2 T^2)`$，把 $`\frac{1}{2}\lambda^2\langle\mathcal{M}\rangle_T`$ 吸收进正二次漂移的一半中；同时把 $`[0, T] = [0, T-\delta_M] \cup [T-\delta_M, T]`$ 分割，得到严格正的确定性逐轨道下界，与 Fatou 引理 $`\mathbb{E}_{\hat{\mathbb{Q}}_M}[\mathcal{E}_T(-\lambda \mathcal{M})] \le 1`$ 矛盾。

## 定量基准（论文中的 Table 2 与 Table 3）

参数：$`T = 0.01`$，$`\sigma_0 = 0.5`$，$`c_1 = -2.0`$，$`q = 0.6`$，$`\vartheta = 1.0`$。（Sepp–Rakhmonov 2023/2026、Theorem 1 与 Theorem 3 之间的适用范围对比见论文 Table 1。）表中各项是直接代入所列公式计算的结果，保留三位有效数字；矢量图由 [`scripts/generate_figures.py`](scripts/generate_figures.py) 生成。

**Table 2（Riemann–Liouville 分数核）：**

| $`H`$ | $`M`$ | $`\delta_M`$ | $`\text{LHS}`$ | 尾部界 | 余量（$`\text{LHS} - \text{Tail}`$） |
| :---: | :---: | :---: | :---: | :---: | :---: |
| 0.10 | $`2.00 \times 10^2`$ | $`3.29 \times 10^{-4}`$ | $`5.32 \times 10^{-6}`$ | $`6.45 \times 10^{-7}`$ | $`+4.67 \times 10^{-6}`$ |
| 0.25 | $`1.32 \times 10^3`$ | $`1.48 \times 10^{-4}`$ | $`1.24 \times 10^{-5}`$ | $`3.11 \times 10^{-6}`$ | $`+9.30 \times 10^{-6}`$ |
| 0.40 | $`1.96 \times 10^4`$ | $`3.49 \times 10^{-5}`$ | $`2.87 \times 10^{-5}`$ | $`1.14 \times 10^{-5}`$ | $`+1.73 \times 10^{-5}`$ |
| 0.50 | $`2.67 \times 10^5`$ | $`7.49 \times 10^{-6}`$ | $`5.00 \times 10^{-5}`$ | $`2.50 \times 10^{-5}`$ | $`+2.50 \times 10^{-5}`$ |

**Table 3（一般完全单调核——$`H=0.25`$ 处的缓变 Gamma 核与指数核）：**

| 核 | 衰减 | $`M`$ | $`\delta_M`$ | $`\text{LHS}`$ | 尾部界 | 余量 |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| Gamma（$`H = 0.25`$） | $`\eta = 0`$ | $`1.32 \times 10^3`$ | $`1.48 \times 10^{-4}`$ | $`1.24 \times 10^{-5}`$ | $`3.11 \times 10^{-6}`$ | $`+9.30 \times 10^{-6}`$ |
| Gamma（$`H = 0.25`$） | $`\eta = 5`$ | $`1.32 \times 10^3`$ | $`1.48 \times 10^{-4}`$ | $`1.25 \times 10^{-5}`$ | $`3.11 \times 10^{-6}`$ | $`+9.44 \times 10^{-6}`$ |
| Gamma（$`H = 0.25`$） | $`\eta = 20`$ | $`1.32 \times 10^3`$ | $`1.48 \times 10^{-4}`$ | $`1.30 \times 10^{-5}`$ | $`3.12 \times 10^{-6}`$ | $`+9.86 \times 10^{-6}`$ |
| Gamma（$`H = 0.25`$） | $`\eta = 50`$ | $`1.32 \times 10^3`$ | $`1.48 \times 10^{-4}`$ | $`1.38 \times 10^{-5}`$ | $`3.13 \times 10^{-6}`$ | $`+1.07 \times 10^{-5}`$ |
| 指数 $`e^{-x t}`$ | $`x = 0`$ | $`2.67 \times 10^5`$ | $`7.49 \times 10^{-6}`$ | $`5.00 \times 10^{-5}`$ | $`2.50 \times 10^{-5}`$ | $`+2.50 \times 10^{-5}`$ |
| 指数 $`e^{-x t}`$ | $`x = 5`$ | $`2.67 \times 10^5`$ | $`7.49 \times 10^{-6}`$ | $`5.08 \times 10^{-5}`$ | $`2.50 \times 10^{-5}`$ | $`+2.59 \times 10^{-5}`$ |
| 指数 $`e^{-x t}`$ | $`x = 20`$ | $`2.67 \times 10^5`$ | $`7.49 \times 10^{-6}`$ | $`5.33 \times 10^{-5}`$ | $`2.50 \times 10^{-5}`$ | $`+2.84 \times 10^{-5}`$ |
| 指数 $`e^{-x t}`$ | $`x = 50`$ | $`2.67 \times 10^5`$ | $`7.49 \times 10^{-6}`$ | $`5.83 \times 10^{-5}`$ | $`2.50 \times 10^{-5}`$ | $`+3.34 \times 10^{-5}`$ |

**阻尼余量的非单调性。** Table 3 中余量的扩大只针对所列的基准参数，并非一般单调性定理。对指数核 $`K(t)=e^{-xt}`$（即单因子族 $`K(t)=w e^{-xt}`$ 在 $`w=1`$ 时的情形），取 $`T=w=q=1`$、$`\sigma_0=2`$、$`A_M=4`$，矛盾余量 $`\text{LHS}-\text{Tail}`$ 在 $`x=0`$ 时为 $`1`$，在 $`x=1`$ 时为 $`68/81<1`$；因此增大指数阻尼反而可能减小余量。

## Lean 4 形式化与验证范围

[`RoughLogSVConjecture45.lean`](RoughLogSVConjecture45.lean) 及配套模块基于 Lean `v4.36.0`、Mathlib `v4.36.0` 以及固定在 `d8ce8e5fcb7e7a22e44f333b457789a32c0b8bd0` 的 MathFinLib 构建。所有构建与公理审计均在 Windows 11 (x64) 上使用 `x86_64-w64-windows-gnu` 版 Lean 4 完成（`lean --version`：version `4.36.0`，commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`，Release），未使用 WSL。确定性 Layer 1 界与 Layer 3 矛盾均经机器验证，不含 `sorry`。连续时间随机层不再作为黑箱存在性假设：`RoughLogSV/Stochastic.lean`、`RoughLogSV/Girsanov.lean`、`RoughLogSV/Invariance.lean`、`RoughLogSV/Resolvent.lean`、`RoughLogSV/Step2.lean` 和 `RoughLogSV/ItoShift.lean` 形式化了 Itô 分部积分、Doléans–Dade Fatou 界、多驱动 Girsanov 倾斜、局部有界 Volterra 被积函数在测度变换下的不变性、分数 Beta/预解恒等式、确定性分数预解反演，以及经典 `K = 1` 的随机反演。`RoughLogSV/Model.lean` 定义了论文中的具体随机 Volterra 模型（`RoughVolterraModel`）。对于奇异情形 `H < 1/2`，`RoughLogSV/Singular/Shift.lean`、`RoughLogSV/Singular/ConvolvedVersion.lean`、`RoughLogSV/Singular/Convolution.lean` 与 `RoughLogSV/Singular/ResolventVersion.lean` 证明了奇异局部 Itô 比较、无界奇异随机 Fubini 恒等式以及 `resolventZ` 构造；`RoughLogSV/Singular/Final.lean` 组装完整桥并证明 `conjecture_4_5_all`，不含 `RoughVolterraBridge` 参数。在 `H = 1/2` 时，`RoughLogSV/Classical.lean` 证明 `conjecture_4_5_classical`，同样不含桥参数。论文模型始终假设 $`S_0 > 0`$（$`S_T/S_0`$ 中约去的初始远期价格）；在 Lean 开发中，`VolterraMartingaleInterface` 与 `GeneralVolterraMartingaleInterface` 都带有 `S₀ : ℝ` 和 `hS₀_pos : 0 < S₀`，并在非空性检验中实例化为 `S₀ = 1`：

- **Sections 1–3（`conjecture_4_5`，分数与经典 $`H \in (0, 1/2]`$）：**
  - *Layer 1（纯实分析与积分估计）：* `resolvent_test_weight_eq`、`constant_test_weight_integral_eq`、`quadratic_variation_domination`、`main_interval_integrand_nonneg`、`endpoint_layer_pointwise_lower_bound`、`boundary_layer_integral_eq`、`split_integral_lower_bound`、`classical_endpoint_specialization` 与 `exists_large_M_contradiction_margin`。
  - *Layer 2（`VolterraMartingaleInterface`）：* 抽取 Girsanov 倾斜、停时 Volterra 预解反演（Abi Jaber–Larsson–Pulido 2019 Lemma 2.1 加确定性 Fubini）、Itô 分部积分，以及 Doléans–Dade 指数所需的 Fatou 引理。
  - *Layer 3（`conjecture_4_5`）：* 结合 Layer 1 与 Layer 2 推出 `I.E_S_T < I.S₀`。
- **Section 4（`Theorem3GeneralKernels`，一般完全单调核）：**
  - *Layer 1（`GeneralKernelParams`）：* 对 `[0, T]` 上满足 `MemLp K 2` 的核 `K` 以及 `[0, T]` 上有限的非负 Radon 预解测度 `L` 建模，要求对几乎处处的 `t ∈ (0, T]` 有 `∫_[0,t] K(t-r) dL(r) = 1`（从而对某个 `t ∈ (0, T/2)` 有 `∫_[0,t] K(t-r) dL(r) > 0`），并无条件证明 `W₂_continuousOn`、`W₂_le`、`W₂_lower_half`、`I₀_pos`、`B_bound_valid`、`integrable_tail`、`tail_le`、`exists_general_M_contradiction_margin`、`general_split_integral_lower_bound` 与 `quadratic_variation_domination_general`。
  - *Layer 2（`GeneralVolterraMartingaleInterface`）：* 在连续全局非负解的常设假设下，对带有有限非负第一类预解的一般 `K ∈ L²([0, T])`，抽取连续时间随机微积分恒等式与 Doléans–Dade 界。
  - *Layer 3（`general_kernel_theorem_3`）：* 结合 Layer 1 与 Layer 2 推出 `I.E_S_T < I.S₀`。
- **Section 5（`NonVacuityChecks`，接口一致性与公理审计）：**
  - 在两个接口的严格局部鞅情形（`E_S_T = 0 < 1 = S₀`）下实例化，并显式验证当 `σ₀ = c₀ = 0` 或 `q = 0`（`β = κ₂`）时，`tilted_system` 的四个内部随机要求可同时成立且不产生矛盾，从而确认矛盾不会来自空洞的字段不相容。
  - `#print axioms` 确认 `conjecture_4_5`、`general_kernel_theorem_3`、`GeneralKernelParams.I₀_pos` 与 `GeneralKernelParams.tail_le` 仅依赖 `[propext, Classical.choice, Quot.sound]`。

### MathFinLib 随机微积分桥（`RoughLogSV/Stochastic.lean` 及配套模块）

[MathFinLib](https://github.com/formal-applied-math/mathfinlib) 固定在 `d8ce8e5fcb7e7a22e44f333b457789a32c0b8bd0`（Lean `v4.36.0`，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，与本项目使用相同的 Mathlib 修订）。其构建会拉取 `MathFinLib`、`BrownianMotion`、`LeanArchitect`、`subverso` 与 `checkdecls`；首次构建会编译这些依赖。

`RoughLogSV/Stochastic.lean` 目前证明了以下与论文对应的随机微积分构件（均已针对同样的三条标准公理完成审计）：

- `exists_two_brownian_family`：带两个独立连续布朗运动（`W^{(0)}, W^{(1)}`）的滤过概率空间。
- `fractionalKernel_isVolterraKernel`：用于 `t^(H−1/2)/Γ(H+1/2)`、`0 < H ≤ 1/2` 的 MathFinLib `IsVolterraKernel`。
- `girsanov_continuous_density`：连续密度 Girsanov 定理，其中可料性与局部有界性由连续适应性推出（Step 1 引擎）。
- `doleans_dade_supermartingale_bound` 与 `stochasticExp_integral_le_one`：Doléans–Dade Fatou 界 Eq. (15)，以及连续局部鞅 `M`（二次变差过程为 `⟨M⟩`）的 `E[exp(M_T − ⟨M⟩_T/2)] ≤ 1`（Step 3.3 与 Step 1 上鞅估计）。
- `step1_brownian_integral_exponential_le_one`：对连续且逐轨道平方可积的被积函数 `σ`，有 `E[exp(∫₀ᵀ σ dB − ½∫₀ᵀ σ² ds)] ≤ 1`（即 `S/S_0 = ℰ(∫σ dW)` 时的 Step 1 估计 `E_Q[S_T] ≤ S_0`）。
- `step1_share_measure_tilt`：在假设 `E[exp(∫₀ᵀσ dB − ½∫₀ᵀσ² ds)] = 1` 下的计价单位测度倾斜：密度测度是概率测度，且 `B_t − ∫₀^{t∧T}σ_s ds` 是同一滤过下的布朗运动。
- `step1_constant_drift_tilt`：对常数 `M`，`exp(M B_T − ½M² T)·Q` 是概率测度，且 `B_t − M·min(t,T)` 在其下是布朗运动（二次步骤的 Cameron–Martin 倾斜）。
- `step2_test_function_differential` 与 `step2_test_function_ibp`：针对检验函数 `φ(t) = (T − t)²` 的 MathFinLib Itô 公式/分部积分：`d((T−t)²Z_t) = (T−t)²dZ_t − 2(T−t)Z_t dt`，因此当 `Z₀ = 0` 时 `∫₀ᵀ φ dZ = 2∫₀ᵀ (T−u)Z_u du`。

配套模块形式化了其余解析桥：

- **`RoughLogSV/Girsanov.lean`**：`step1_multi_driver_share_measure_tilt`（双驱动计价单位测度倾斜：在密度测度下 `(B⁰ − ∫σ, B¹)` 构成布朗族）与 `step1_multi_driver_linear_combination`（漂移为 `−a∫σ` 的单位线性组合）。
- **`RoughLogSV/Invariance.lean`**：`localItoMod_ae_eq_of_absolutelyContinuous`、`isVolterraSolution_of_localItoMod_ae_eq` 与 `isVolterraSolution_of_absolutelyContinuous_sameDriver_of_continuous`（等价测度及连续/有界系数下 Volterra 解的不变性）。
- **`RoughLogSV/Resolvent.lean`**：`intervalIntegral_triangle_swap`、`resolvent_beta_integral_eq`、`deterministic_resolvent_weight_identity` 与 `ModelParams.resolvent_weight_identity`（Step 2 确定性 Fubini 归约到 `W₂` 权重）。
- **`RoughLogSV/Assembly.lean`**：时域转换 `p.T ↔ horizon p : ℝ≥0`、`timeMeasure ↔ intervalIntegral`，以及 `W₂`/`leadingTerm` 之间的桥接。
- **`RoughLogSV/ItoShift.lean`**：局部 Itô 漂移平移恒等式 `localItoMod_eq_add_of_integralOperator`、`localItoMod_sub_driftPath` 及其模型特化 `shareIto_of_locallyBounded`、`constIto_of_locallyBounded`。
- **`RoughLogSV/Classical.lean`**：在 `H = 1/2` 时消去 `RoughVolterraBridge`（`classicalBridge`），并证明不含桥参数的 `conjecture_4_5_classical`。
- **`RoughLogSV/Singular/Shift.lean`**：`singular_shareIto` 与 `singular_constIto`，即计价单位倾斜与常漂移倾斜的奇异核局部 Itô 平移定理。
- **`RoughLogSV/Singular/Fubini.lean`**：`H < 1/2` 时的分数核 Beta/预解归约与 `resolventZ` 桥构造。
- **`RoughLogSV/Singular/NoSimultaneous.lean`**：去掉同时刻 Volterra 方程假设，把奇异步骤归约为逐时刻方程加一个随机卷积恒等式。
- **`RoughLogSV/Singular/ConvolvedMeasurable.lean`** 与 **`RoughLogSV/Singular/ConvolvedVersion.lean`**：通过在 `volterraExit` 水平处停时，构造 `convolvedMartingale` 的联合可测全局版本。
- **`RoughLogSV/Singular/Convolution.lean`**：证明无界奇异随机 Fubini 恒等式 `stochasticConvolutionIdentityVersion`（及其有界过程辅助引理），不对状态作有界性假设。
- **`RoughLogSV/Singular/VersionNoSim.lean`**、**`RoughLogSV/Singular/ResolventVersion.lean`**、**`RoughLogSV/Singular/Bridge.lean`** 与 **`RoughLogSV/Singular/Final.lean`**：组装基于版本的预解反演、构造 `singularBridge`，并对所有 `0 < H ≤ 1/2` 证明不含 `RoughVolterraBridge` 参数的 `conjecture_4_5_all : ∫ ω, M.priceDensity ω ∂M.μ < 1`。

**形式化边界。** 模型 `RoughVolterraModel` 包含论文中的假设：Volterra 方程存在连续非负解。Lean 对每个这样的模型都不带桥参数地证明了 `conjecture_4_5_all`，但解的整体存在性、唯一性与非负性并未在 Lean 中证明。一般完全单调核定理 `general_kernel_theorem_3` 同样以连续全局非负解为常设假设；在 Lean 中它仍以抽象接口 `GeneralVolterraMartingaleInterface` 为条件，该接口打包了连续时间随机归约，而 Gripenberg 第一类预解存在定理未形式化。

### Corollary 4 的可选连续性判据

[`RoughLogSVContinuity`](RoughLogSVContinuity/README.md)（由 Wei Wang 贡献）研究 Corollary 4 在严格局部鞅情形下的连续解假设。对非零完全单调核 $`K \in L^2_{\mathrm{loc}}`$，令

$$
I(K)=\int_1^\infty \sqrt{\int_0^{e^{-x^2}}K(s)^2\,\mathrm{d}s}\,\mathrm{d}x.
$$

在连续双分量布朗噪声、$`\mathcal F_0`$ 中的零测集，以及 $`\sigma_0,\theta>0`$、$`\kappa_1,\kappa_2,\varepsilon\ge0`$、$`\beta>\kappa_2`$ 的条件下，波动率方程存在全局连续适应解，当且仅当 $`I(K)<\infty`$（`Entropy.continuous_iff_integral`）。加入价格方程、$`B(0)=0`$ 与 $`S_0>0`$ 后，完整系统适定，当且仅当 $`I(K)<\infty`$（`Entropy.equation_one_iff_integral`），并且此时波动率非负、价格为正、轨道唯一，且 $`\mathbb E[S_T]<S_0`$。

对数条件 $`\int_0^h K(s)^2\,\mathrm{d}s \log(1/h)\to0`$ 必要但不充分：存在显式的完全单调核满足该条件，却仍没有连续解，即使 $`\varepsilon=0`$ 也是如此。此外还有适定的核不落在任何正幂界内，也不属于任何 $`L^q(0,1)`$（$`q>2`$）。

加权条件 $`J(K)=\int_0^1 |K(t)|/\sqrt{t}\,\mathrm{d}t<\infty`$ 等价于 Hamaguchi 的谱权重条件。积分判据推出 $`J(K)<\infty`$，而在完全单调核类中 $`J(K)<\infty`$ 又推出局部平方可积性。上述反例具有有限的 $`J(K)`$，并满足对数极限，却不满足积分检验。对受控局部 $`L^2`$ 逼近 $`K_n\to K`$，完整系统对 $`K`$ 适定当且仅当 $`\sup_n I(K_n)<\infty`$；对反例作截断，可得到适定的有限混合，且 $`I(K_n)\to\infty`$。该判据只涉及连续适应解，不覆盖弱解或时间可积解，也不覆盖 $`\beta\le\kappa_2`$ 或一般变号核。运行 `lake build RoughLogSVContinuity` 可检查这个可选目标；CI 工作流会构建并审计全部 16 个主要结果。

**证明路线。** 对 $`I(K)`$ 作二进分解，可把积分检验化为壳层和条件。必要性使用嵌套时间区间上的局部化指数权重与适应乘子的 Fatou 估计，并不假设随机积分在给定乘子时条件高斯。充分性对核作正则化，控制停时增量与退出，再用 Cauchy 论证过渡到连续解。上述反例、加权判据与受控截断结论均在链接目标中证明；完整证明步骤与声明链接见 [`RoughLogSVContinuity/README.md`](RoughLogSVContinuity/README.md)。

### 局限性与未来方向

以下局限针对原始证明目标。上面的可选扩展只在其声明的参数范围内处理存在性与非负性。

- **模型存在性与正性。** MathFinLib 的 `exists_isVolterraSolution_of_isLipschitzCoeff` 覆盖全局 Lipschitz 系数。论文中的漂移 `(κ₁ + κ₂ x)(θ − x)` 在 `κ₂ > 0` 时为二次，而分数核在 `H < 1/2` 时奇异。要得到不带模型假设的版本，需要局部 Lipschitz 截断、停时或无爆炸估计以及正性论证，并进一步组装出 `∀ p : ModelParams, ∃ M : RoughVolterraModel p`。这是当前形式化的主要缺口。
- **一般完全单调核。** 在 `RoughLogSVConjecture45.lean` 中，一般定理仍以 `GeneralVolterraMartingaleInterface` 和连续全局非负解的常设假设为条件；Gripenberg–Londen–Staffans 定理未完整形式化。在 `RoughLogSVContinuity` 中，Theorem 3 与 Corollary 4 直接由给定解证明，第一类预解存在性对递减核形式化；一般变号预解的唯一性未形式化。连续解判据覆盖所声明的 `θ > 0, ε ≥ 0, β > κ₂` 范围，不覆盖弱解或时间可积解。
- **鞅边界。** Corollary 2 的充分性一半（`κ₂ ≥ β` 时成为真正的鞅），包括经典 `H = 1/2` 端点，依赖所引用的结果，未单独形式化。Lean 定理证明的是必要性方向 `β > κ₂ ⇒ E[S_T] < S₀`。
- **随机方法的适用范围。** Theorem 3 的证明使用 `L ≥ 0` 与 `σ ≥ 0`。本文证明不覆盖第一类预解变号的核，以及波动率扩散增长快于倾斜二次漂移平方根的情形；全变差界仍可控制端点尾项，但主区间的逐点下界需要额外条件。`H < 1/2` 时 `σ` 的几乎必然严格正性与平稳分布仍是开放问题。
- **数值证据。** Table 2 与 Table 3 报告的是所列界在给定基准参数下的有限参数取值，保留三位有效数字。它们用来说明矛盾余量的符号与大小，不是区间算术证书，也不穷尽允许的参数范围。经过认证的区间算术与更宽参数扫描是自然的后续工作。
- **边界与低维情形。** 论文指出可通过缩小 `t ∈ (0, T]` 推广到 `σ₀ = 0` 且 `c₀ > 0`，以及 `c₀ < 0`；这些推广未作为单独的 Lean 定理形式化。Lean 参数结构比论文略一般：允许 `θ ≥ 0`，且不限制 `ε` 的符号；这些更弱的假设不影响必要性结论。

### 本地构建与图形再生成

```bash
lake exe cache get   # if fetching Mathlib cache for the first time
lake build
lake build RoughLogSVContinuity   # optional continuity-criterion target

# Regenerate vector figures in paper/figures.typ
python scripts/generate_figures.py
```

## 面向 Agent 的同行评审指南

本节面向自动评审器和研究型 Agent。评审应分别判断数学命题、论文与 Lean 形式化；除非任务明确要求修改，否则评审过程保持只读。

**事实基准。**

- 形式化目标：`RoughLogSVSingularFinal.conjecture_4_5_all`（分数核 `0 < H ≤ 1/2`）与 `RoughLogSVConjecture45.general_kernel_theorem_3`（一般完全单调核，条件为 `GeneralVolterraMartingaleInterface`）。可选目标为 `RoughLogSVContinuity`，见 [`RoughLogSVContinuity/README.md`](RoughLogSVContinuity/README.md)。
- 适用范围以 Lean 声明以及“Lean 4 形式化与验证范围”“局限性与未来方向”中的常设假设为准：`RoughVolterraModel` 假设连续全局非负解存在；`GeneralVolterraMartingaleInterface` 尚未被无条件实例化；`RoughLogSVContinuity` 只覆盖连续适应解。不要把已披露的假设当作隐藏假设报告；若 Lean 声明、论文主张与 README 出现不一致，则应报告。
- Left to Solve 条目是另一份 Lean 命题，不是可直接导入的等价证明；详见“优先级、版本历史与 Left to Solve 形式化”。

**必做检查（只读）。**

1. 查看改动 diff，并对照论文与 Lean 中对应声明及其上下文证明。
2. 运行源码卫生检查：`python3 scripts/check_lean_hygiene.py`（Windows 可用 `python scripts/check_lean_hygiene.py`）。该检查是源码门禁，不等同于内核证明审计。
3. 在固定工具链的干净环境中运行 `lake build` 与 `lake build RoughLogSVContinuity`。同一个 `.lake` 目录内不要并发启动多个 Lake 写入/构建任务。确认退出码为 0，并确认 `#print axioms` 只出现 `[propext, Classical.choice, Quot.sound]`。
4. 文档改动须在 `paper/` 中编译中英文 Typst 论文，并核对 README 与论文的陈述、公式、链接和数值表是否一致；不要手工修改生成的 PDF。
5. 如果某条命令无法运行，须明确说明，并区分“静态检查”与“已执行的验证”。

**重点核查。**

- 命题保真度：每条 Lean 声明的前提与结论是否与论文/README 一致；核对 `H`、`ε`、`θ`、`κ_i`、`β`、`σ_0`、时域、非负性与测度论约定。
- 非空性：检查 `NonVacuityChecks` 与接口一致性，确认常设假设彼此相容，不存在静默矛盾。
- 证明完整性：可执行代码中没有 `sorry`/`admit`、自定义公理、`opaque`、`unsafe`、`native_decide` 或编译器信任漏洞；`conjecture_4_5_all` 不暗含桥参数；所引外部定理确实适用。
- 边界主张：区分已证明的必要性与引用的充分性（`Corollary 2`），区分可选连续性判据与主定理；在声称存在缺口前先检查已披露的局限。
- 文档一致性：数学公式、数值表、引用和 Left to Solve 对比须与实现一致；不得声称仓库或链接无法支持的优先权或外部结论。

**报告格式。**

使用严重级别 `blocking`、`major`、`minor`、`question`。每条发现给出 `path:line`、被质疑的主张或命令、最小证据或复现步骤，以及最小修复建议。明确列出实际执行的检查及其退出状态；未检查项标为 `not checked`，不要暗示已经通过。不要为了让检查通过而弱化定理、增加公理或删除边界说明。

## 优先级、版本历史与 Left to Solve 形式化

初始提交 `c7079bf`（2026 年 11 月 27 日）已包含论文的四个主要证明步骤：计价单位测度归约、常漂移 Cameron–Martin 倾斜、带二次检验函数的第一类预解，以及 Doléans–Dade 上鞅矛盾。

同一来源猜想在 Left to Solve 上还有一份独立形式化，问题 ID 为 [`finance-rough-volatility-strict-martingale`](https://lefttosolve.com/p/finance-rough-volatility-strict-martingale)。公开记录显示，[`@Pampasgras`](https://github.com/Pampasgras) 的证明已于 2026 年 12 月 25 日在 [PR #369937](https://github.com/lefttosolve2/open-math-agents/pull/369937) 中合并；问题页面目前将该证明标记为已接受，而形式化声明仍在验证中。本仓库没有独立复查或重新编译该证明。

两份形式化针对的是分数核 `0 < H < 1/2` 下的同一数学命题，但它们并不是同一个 Lean 命题：

- Left to Solve 的声明在任意滤过概率空间上使用其自有的 `IsBrownianPair`、`IsItoIntegral`、`IsVolatility` 与 `IsPrice` 定义。它限制 `0 < H < 1/2` 与 `ε > 0`；其 `main` 对每个 `T > 0` 量化，并给出结论 `∫⁻ ω, ENNReal.ofReal (S T ω) ∂P < ENNReal.ofReal S₀`。
- 本仓库使用 `ModelParams` 与 `RoughVolterraModel`，配合 MathFinLib 布朗族与局部 Itô 积分。`conjecture_4_5_all` 在固定时域 `p.T` 下给出 `∫ ω, M.priceDensity ω ∂M.μ < 1`；它覆盖 `H ≤ 1/2`，在 Lean 中不限制 `ε` 的符号（论文假设 `ε ≥ 0`），并额外给出一般完全单调核定理。
- 已接受的 Left to Solve 证明使用时间平均 Volterra 方程、有限 Riemann 和、指数不等式与漂移转移论证。本仓库的证明使用计价单位测度倾斜、常漂移倾斜、第一类预解与 Doléans–Dade 估计。

因此，本仓库的 Lean 开发不能作为替代证明直接放入 `proofs/finance-rough-volatility-strict-martingale.lean`。它没有提交到该条目，已有的已接受证明仍是另一份独立形式化。仅凭 Git 时间戳不能确定优先权；这里可核实的事实是提交历史与 Left to Solve 的公开记录。

## 仓库结构

```text
.
├── .github/workflows/lean.yml
├── .gitignore
├── README.md
├── README_zh.md
├── lakefile.toml
├── lake-manifest.json
├── lean-toolchain
├── RoughLogSVConjecture45.lean
├── RoughLogSV.lean
├── RoughLogSV/
│   ├── Assembly.lean
│   ├── Classical.lean
│   ├── Girsanov.lean
│   ├── Invariance.lean
│   ├── ItoShift.lean
│   ├── Model.lean
│   ├── Resolvent.lean
│   ├── Step2.lean
│   ├── Stochastic.lean
│   └── Singular/
│       ├── Bridge.lean
│       ├── ConvolvedMeasurable.lean
│       ├── ConvolvedVersion.lean
│       ├── Convolution.lean
│       ├── Final.lean
│       ├── Fubini.lean
│       ├── NoSimultaneous.lean
│       ├── ResolventVersion.lean
│       ├── Shift.lean
│       └── VersionNoSim.lean
├── RoughLogSVContinuity.lean
├── RoughLogSVContinuity/
├── scripts/
│   ├── check_lean_hygiene.py
│   └── generate_figures.py
└── paper/
    ├── RoughLogSV_Conjecture45.pdf
    ├── RoughLogSV_Conjecture45_zh.pdf
    ├── bibliography.bib
    ├── figures.typ
    ├── rough_logsv_conjecture_4_5.typ
    └── rough_logsv_conjecture_4_5_zh.typ
```

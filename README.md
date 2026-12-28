# Proof of the Martingale Necessity Conjecture for Rough Log-Normal Stochastic Volatility with Quadratic Drift

[![GitHub Actions Workflow Status](https://img.shields.io/github/actions/workflow/status/HYwooo/rough-logsv-conjecture45/lean.yml?style=flat-square&logo=github)](https://github.com/HYwooo/rough-logsv-conjecture45/actions/workflows/lean.yml)

**Authors:** Huayang WU (Individual Researcher) and Wei WANG (University of Macau)

**中文说明：** [`README_zh.md`](README_zh.md)

**Paper PDF:** [`paper/RoughLogSV_Conjecture45.pdf`](paper/RoughLogSV_Conjecture45.pdf) ([中文版 PDF](paper/RoughLogSV_Conjecture45_zh.pdf))

**Typst Source:** [`paper/rough_logsv_conjecture_4_5.typ`](paper/rough_logsv_conjecture_4_5.typ) & [`paper/bibliography.bib`](paper/bibliography.bib)

**Lean 4 Scope:** [`RoughLogSVConjecture45.lean`](RoughLogSVConjecture45.lean) and companion modules (Lean `v4.36.0`, Mathlib `v4.36.0`, MathFinLib `d8ce8e5`, zero `sorry`) formalize the deterministic real-analysis bounds, the stochastic-calculus reduction, and Conjecture 4.5 for the concrete fractional model in both regimes `H < 1/2` and `H = 1/2` (`RoughLogSVSingularFinal.conjecture_4_5_all`), under the model's standing assumption that a continuous non-negative Volterra solution exists. No `RoughVolterraBridge` or auxiliary stochastic-calculus hypothesis remains. The general completely monotone-kernel theorem is stated under the same continuous global non-negative solution assumption and remains conditional on the abstract `GeneralVolterraMartingaleInterface`. The opt-in [`RoughLogSVContinuity`](RoughLogSVContinuity/README.md) target (contributions by Wei Wang) proves the continuous-solution criterion for nonzero completely monotone kernels and an explicit counterexample showing the logarithmic condition is not sufficient.

## Overview

This repository contains the manuscript and Lean 4 formalization settling **Conjecture 4.5** of Sepp and Rakhmonov (2026, `arXiv:2611.32791`), unified with the classical diffusion endpoint $`H = 1/2`$ (Sepp and Rakhmonov, 2023, Theorem 3.7), and further extending the necessity argument to **general completely monotone Volterra kernels** $`K \in L^2([0, T])`$ via Gripenberg–Londen–Staffans (1990) first-kind resolvent measures, for models admitting a continuous global non-negative solution (the standing assumption throughout).

Under the pricing measure $`\mathbb{Q}`$ with fractional Riemann–Liouville kernel $`K(t) = t^{H - 1/2}/\Gamma(H + 1/2)`$ ($`H \in (0, 1/2]`$), or more generally a non-trivial completely monotone kernel $`K \in L^2_{\mathrm{loc}}([0, \infty))`$ under the standing assumption that a continuous global non-negative solution exists, the forward price $`S_t`$ and instantaneous volatility $`\sigma_t`$ satisfy:

$$
\frac{\mathrm{d}S_t}{S_t} = \sigma_t\,\mathrm{d}W_t^{(0)}, \qquad \sigma_t = \sigma_0 + \int_0^t K(t-s)\Big[(\kappa_1 + \kappa_2 \sigma_s)(\theta - \sigma_s)\,\mathrm{d}s + \beta \sigma_s\,\mathrm{d}W_s^{(0)} + \epsilon \sigma_s\,\mathrm{d}W_s^{(1)}\Big].
$$

- **Theorem 1 (Unified Martingale Necessity, Fractional Case):** Assume the model admits a continuous global non-negative solution $`(S, \sigma)`$; for any $`H \in (0, 1/2]`$, initial forward price $`S_0 > 0`$ (model assumption), $`\sigma_0 > 0`$, $`\theta > 0`$, $`\kappa_1 \ge 0`$, $`\kappa_2 \ge 0`$, $`\epsilon \ge 0`$, and $`\beta \in \mathbb{R}`$ (so $`c_0 = \kappa_1 \theta \ge 0`$), if $`\beta > \kappa_2`$ then $`\mathbb{E}_{\mathbb{Q}}[S_T] < S_0`$ for every $`T > 0`$ (no strict positivity or $`L\log L`$ assumption required; as noted in the Remark, the proof also extends to $`\sigma_0 = 0, c_0 > 0`$ and to $`c_0 < 0`$ by shrinking $`t \in (0, T]`$).
- **Corollary 2 (Exact Martingality Boundary, Fractional Case):** Combined with Sepp and Rakhmonov (2026, Theorem 4.3; covering $`\epsilon = 0`$ via Theorem 2.2 and $`H = 1/2`$ via Sepp and Rakhmonov 2023, Theorem 3.7), $`S`$ is a true $`\mathbb{Q}`$-martingale on $`[0, T]`$ if and only if $`\kappa_2 \ge \beta`$.
- **Theorem 3 (Extension to General Completely Monotone Kernels):** For every $`T > 0`$, let $`K \in L^2([0, T])`$ be completely monotone and not identically zero (hence admitting a unique non-negative Radon first-kind resolvent measure $`L`$ with $`L([0, T]) < \infty`$ by Gripenberg–Londen–Staffans 1990, Theorem 5.5.4). Suppose the model with kernel $`K`$ admits a continuous global non-negative solution $`(S, \sigma)`$ with $`S_0 > 0`$, $`\sigma_0 > 0`$, $`\theta > 0`$, $`\kappa_1, \kappa_2, \epsilon \ge 0`$, and $`\beta > \kappa_2`$ (so $`c_0 = \kappa_1\theta \ge 0`$). Then $`\mathbb{E}_{\mathbb{Q}}[S_T] < S_0`$ — with explicit resolvent weight $`W_2(s) = 2\int_{[0, T-s]}(T-s-r)\,L(\mathrm{d}r)`$, $`I_0(T) = \int_0^T W_2(s)\,\mathrm{d}s \ge (T^2/8)L([0, T/2]) > 0`$, $`B(\delta) \le 2L([0, T])/\delta`$, and $`\mathrm{Tail}(\delta) \le (2L([0, \delta])^2 / q)\delta`$.
- **Corollary 4 & Examples 1–3:** Under the same continuous global non-negative solution assumption and parameter regime as Theorem 3, covers any non-zero completely monotone kernel $`K \in L^2_{\mathrm{loc}}(\mathbb{R}_+)`$ for every $`T > 0`$, and specializes closed-form $`L`$ and $`(W_2, I_0, L([0, T]))`$ for **tempered power-law (Gamma)** kernels $`K_{\alpha,\eta}(t) = e^{-\eta t} t^{\alpha-1}/\Gamma(\alpha)`$, **finite multi-factor Markovian & infinite exponential mixtures**, and **shifted power-law** kernels $`(t + \varepsilon)^{\alpha - 1}`$.

The continuous global non-negative solution hypothesis is part of these general-kernel statements: $`K \in L^2_{\mathrm{loc}}`$ alone does not guarantee that a continuous solution exists (see the continuity criterion below).

## Proof Structure

1. **Share-measure reduction:** Assuming $`\mathbb{E}_{\mathbb{Q}}[S_T] = S_0`$ defines $`\hat{\mathbb{Q}} \sim \mathbb{Q}`$ via $`\mathrm{d}\hat{\mathbb{Q}}/\mathrm{d}\mathbb{Q}\vert_{\mathcal{F}_T} = S_T/S_0`$, flipping the quadratic drift to $`+q \hat{\sigma}_s^2`$ with $`q := \beta - \kappa_2 > 0`$.
2. **Constant-drift Cameron–Martin tilt:** Tilting by $`\exp(M \hat{B}_T - \frac{1}{2}M^2 T)`$ shifts the linear drift $`c_1 \mapsto A_M := c_1 + \vartheta M \to +\infty`$ on $`[0, T]`$.
3. **First-kind resolvent & quadratic test function:** For integers $`n > \sigma_0`$, localizing by $`\tau_n := \inf\{t \in [0, T] : \hat{\sigma}_t \ge n\} \wedge T`$ and decomposing the stopped process $`Z^{\tau_n}`$ into drift and martingale parts makes the stopped coefficients bounded on $`[0, \tau_n]`$: the stopped martingale has bounded quadratic-variation density $`\theta_{\mathrm{alt}}^2 \hat{\sigma}_s^2 \mathbf{1}_{[0, \tau_n]}(s)`$, so Abi Jaber–Larsson–Pulido (2019, Lemma 2.1) together with $`K * L = 1`$ a.e. gives $`(L * (K * \mathrm{d}M^{(n)}))_t = M^{(n)}_t`$, while deterministic Fubini (justified by $`K \in L^2([0, T])`$, $`L([0, T]) < \infty`$, and bounded stopped drift) gives $`(L * (K * \mathrm{d}D^{(n)}))_t = D^{(n)}_t`$. Choosing a jointly measurable version of $`X^{(n)} = K * \mathrm{d}Z^{\tau_n}`$, Tonelli's theorem on $`\Omega \times [0, T]`$ and the fact that convolution with a finite measure preserves Lebesgue-null sets transfer the identity from $`\{\tau_n = T\}`$ (exhausted by $`n > \sigma_0`$) to Lebesgue-a.e. $`t`$; sample-path continuity and dominated convergence then yield $`Z_t = (L * (\hat{\sigma} - \sigma_0))_t`$ simultaneously for all $`t \in [0, T]`$ a.s. (ALP Lemma 2.6 is not used: after stopping, the coefficients $`\mathbf{1}_{[0, \tau_n]} b`$ and $`\mathbf{1}_{[0, \tau_n]} \sigma`$ are only bounded and predictable, not continuous.) Testing $`\mathrm{d}Z_u`$ against $`\varphi(u) = (T - u)^2`$ yields a unified identity for all $`H \in (0, 1/2]`$.
4. **Doléans–Dade supermartingale & boundary-layer splitting:** Choosing $`\lambda = q/(\vartheta^2 T^2)`$ absorbs $`\frac{1}{2}\lambda^2\langle\mathcal{M}\rangle_T`$ into half of the positive quadratic drift, while splitting $`[0, T] = [0, T-\delta_M] \cup [T-\delta_M, T]`$ yields a strictly positive deterministic pathwise lower bound contradicting Fatou's lemma $`\mathbb{E}_{\hat{\mathbb{Q}}_M}[\mathcal{E}_T(-\lambda \mathcal{M})] \le 1`$.

## Quantitative Benchmarks (Tables 2 & 3 in Paper)

Parameters: $`T = 0.01`$, $`\sigma_0 = 0.5`$, $`c_1 = -2.0`$, $`q = 0.6`$, $`\vartheta = 1.0`$. (See Table 1 in the paper for a scope comparison between Sepp–Rakhmonov 2023/2026, Theorem 1, and Theorem 3.) Table entries are direct evaluations of the displayed formulas, rounded to three significant figures; the vector figures are generated by [`scripts/generate_figures.py`](scripts/generate_figures.py).

**Table 2 (Riemann–Liouville fractional kernel):**

| $`H`$ | $`M`$ | $`\delta_M`$ | $`\text{LHS}`$ | Tail bound | Margin ($`\text{LHS} - \text{Tail}`$) |
| :---: | :---: | :---: | :---: | :---: | :---: |
| 0.10 | $`2.00 \times 10^2`$ | $`3.29 \times 10^{-4}`$ | $`5.32 \times 10^{-6}`$ | $`6.45 \times 10^{-7}`$ | $`+4.67 \times 10^{-6}`$ |
| 0.25 | $`1.32 \times 10^3`$ | $`1.48 \times 10^{-4}`$ | $`1.24 \times 10^{-5}`$ | $`3.11 \times 10^{-6}`$ | $`+9.30 \times 10^{-6}`$ |
| 0.40 | $`1.96 \times 10^4`$ | $`3.49 \times 10^{-5}`$ | $`2.87 \times 10^{-5}`$ | $`1.14 \times 10^{-5}`$ | $`+1.73 \times 10^{-5}`$ |
| 0.50 | $`2.67 \times 10^5`$ | $`7.49 \times 10^{-6}`$ | $`5.00 \times 10^{-5}`$ | $`2.50 \times 10^{-5}`$ | $`+2.50 \times 10^{-5}`$ |

**Table 3 (General completely monotone kernels — tempered Gamma at $`H=0.25`$ and exponential):**

| Kernel | Decay | $`M`$ | $`\delta_M`$ | $`\text{LHS}`$ | Tail bound | Margin |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| Gamma ($`H = 0.25`$) | $`\eta = 0`$ | $`1.32 \times 10^3`$ | $`1.48 \times 10^{-4}`$ | $`1.24 \times 10^{-5}`$ | $`3.11 \times 10^{-6}`$ | $`+9.30 \times 10^{-6}`$ |
| Gamma ($`H = 0.25`$) | $`\eta = 5`$ | $`1.32 \times 10^3`$ | $`1.48 \times 10^{-4}`$ | $`1.25 \times 10^{-5}`$ | $`3.11 \times 10^{-6}`$ | $`+9.44 \times 10^{-6}`$ |
| Gamma ($`H = 0.25`$) | $`\eta = 20`$ | $`1.32 \times 10^3`$ | $`1.48 \times 10^{-4}`$ | $`1.30 \times 10^{-5}`$ | $`3.12 \times 10^{-6}`$ | $`+9.86 \times 10^{-6}`$ |
| Gamma ($`H = 0.25`$) | $`\eta = 50`$ | $`1.32 \times 10^3`$ | $`1.48 \times 10^{-4}`$ | $`1.38 \times 10^{-5}`$ | $`3.13 \times 10^{-6}`$ | $`+1.07 \times 10^{-5}`$ |
| Exponential $`e^{-x t}`$ | $`x = 0`$ | $`2.67 \times 10^5`$ | $`7.49 \times 10^{-6}`$ | $`5.00 \times 10^{-5}`$ | $`2.50 \times 10^{-5}`$ | $`+2.50 \times 10^{-5}`$ |
| Exponential $`e^{-x t}`$ | $`x = 5`$ | $`2.67 \times 10^5`$ | $`7.49 \times 10^{-6}`$ | $`5.08 \times 10^{-5}`$ | $`2.50 \times 10^{-5}`$ | $`+2.59 \times 10^{-5}`$ |
| Exponential $`e^{-x t}`$ | $`x = 20`$ | $`2.67 \times 10^5`$ | $`7.49 \times 10^{-6}`$ | $`5.33 \times 10^{-5}`$ | $`2.50 \times 10^{-5}`$ | $`+2.84 \times 10^{-5}`$ |
| Exponential $`e^{-x t}`$ | $`x = 50`$ | $`2.67 \times 10^5`$ | $`7.49 \times 10^{-6}`$ | $`5.83 \times 10^{-5}`$ | $`2.50 \times 10^{-5}`$ | $`+3.34 \times 10^{-5}`$ |

**Non-monotonicity of the damping margin.** The widening in Table 3 is specific to the listed benchmark parameters and is not a general monotonicity theorem. For the exponential kernel $`K(t)=e^{-xt}`$ (the single-factor family $`K(t)=w e^{-xt}`$ at $`w=1`$) with $`T=w=q=1`$, $`\sigma_0=2`$, and $`A_M=4`$, the contradiction margin $`\text{LHS}-\text{Tail}`$ is $`1`$ at $`x=0`$ and $`68/81<1`$ at $`x=1`$; increasing exponential damping can therefore decrease the margin.

## Lean 4 Formalization & Verification Scope

[`RoughLogSVConjecture45.lean`](RoughLogSVConjecture45.lean) and its companion modules are built against Lean `v4.36.0`, Mathlib `v4.36.0`, and MathFinLib pinned at `d8ce8e5fcb7e7a22e44f333b457789a32c0b8bd0`. All builds and axiom audits were run on Windows 11 (x64) with the `x86_64-w64-windows-gnu` Lean 4 build (`lean --version`: version `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Release); WSL was not used. The deterministic Layer 1 bounds and Layer 3 contradiction are machine-verified without `sorry`. The continuous-time stochastic layer is no longer left as a black-box existential: `RoughLogSV/Stochastic.lean`, `RoughLogSV/Girsanov.lean`, `RoughLogSV/Invariance.lean`, `RoughLogSV/Resolvent.lean`, `RoughLogSV/Step2.lean`, and `RoughLogSV/ItoShift.lean` formalize Itô integration by parts, the Doléans–Dade Fatou bound, multi-driver Girsanov tilts, measure-change invariance for locally bounded Volterra integrands, the fractional Beta/resolvent identities, the deterministic fractional resolvent inversion, and the classical `K = 1` stochastic inversion. `RoughLogSV/Model.lean` defines the paper's concrete stochastic Volterra model (`RoughVolterraModel`). For the singular regime `H < 1/2`, `RoughLogSV/Singular/Shift.lean`, `RoughLogSV/Singular/ConvolvedVersion.lean`, `RoughLogSV/Singular/Convolution.lean`, and `RoughLogSV/Singular/ResolventVersion.lean` prove the singular local-Itô comparisons, the unbounded singular stochastic-Fubini identity, and the `resolventZ` construction; `RoughLogSV/Singular/Final.lean` assembles the full bridge and proves `conjecture_4_5_all` with no `RoughVolterraBridge` parameter. At `H = 1/2`, `RoughLogSV/Classical.lean` proves `conjecture_4_5_classical`, also with no bridge parameter. The paper's model assumes $`S_0 > 0`$ throughout (the initial forward price divided out in $`S_T/S_0`$); in the Lean development both `VolterraMartingaleInterface` and `GeneralVolterraMartingaleInterface` carry `S₀ : ℝ` together with `hS₀_pos : 0 < S₀`, instantiated as `S₀ = 1` in the non-vacuity checks:

- **Sections 1–3 (`conjecture_4_5`, Fractional & Classical $`H \in (0, 1/2]`$):**
  - *Layer 1 (Pure Real Analysis & Integral Estimates):* `resolvent_test_weight_eq`, `constant_test_weight_integral_eq`, `quadratic_variation_domination`, `main_interval_integrand_nonneg`, `endpoint_layer_pointwise_lower_bound`, `boundary_layer_integral_eq`, `split_integral_lower_bound`, `classical_endpoint_specialization`, and `exists_large_M_contradiction_margin`.
  - *Layer 2 (`VolterraMartingaleInterface`):* Isolates Girsanov tilts, stopped Volterra resolvent inversion (Abi Jaber–Larsson–Pulido 2019 Lemma 2.1 plus deterministic Fubini), Itô integration by parts, and Fatou's lemma for the Doléans–Dade exponential.
  - *Layer 3 (`conjecture_4_5`):* Combines Layer 1 and Layer 2 to derive `I.E_S_T < I.S₀`.
- **Section 4 (`Theorem3GeneralKernels`, General Completely Monotone Kernels):**
  - *Layer 1 (`GeneralKernelParams`):* Models a kernel `K` with `MemLp K 2` on `[0, T]` and a finite non-negative Radon resolvent measure `L` on `[0, T]` satisfying `∫_[0,t] K(t-r) dL(r) = 1` for a.e. `t ∈ (0, T]` (whence `∫_[0,t] K(t-r) dL(r) > 0` for some `t ∈ (0, T/2)`), and unconditionally proves `W₂_continuousOn`, `W₂_le`, `W₂_lower_half`, `I₀_pos`, `B_bound_valid`, `integrable_tail`, `tail_le`, `exists_general_M_contradiction_margin`, `general_split_integral_lower_bound`, and `quadratic_variation_domination_general`.
  - *Layer 2 (`GeneralVolterraMartingaleInterface`):* Isolates the continuous-time stochastic-calculus identity and Doléans–Dade bound for general `K ∈ L²([0, T])` with a finite non-negative first-kind resolvent, under the standing continuous global non-negative solution assumption.
  - *Layer 3 (`general_kernel_theorem_3`):* Combines Layer 1 and Layer 2 to derive `I.E_S_T < I.S₀`.
- **Section 5 (`NonVacuityChecks`, Interface Consistency & Axiom Audit):**
  - Instantiates both interfaces in the strict-local-martingale regime (`E_S_T = 0 < 1 = S₀`) and explicitly verifies that all four inner stochastic requirements of `tilted_system` hold simultaneously without contradiction when either `σ₀ = c₀ = 0` or `q = 0` (`β = κ₂`), confirming contradictions cannot arise from vacuous field incompatibilities.
  - `#print axioms` confirms `conjecture_4_5`, `general_kernel_theorem_3`, `GeneralKernelParams.I₀_pos`, and `GeneralKernelParams.tail_le` depend solely on `[propext, Classical.choice, Quot.sound]`.

### MathFinLib stochastic-calculus bridge (`RoughLogSV/Stochastic.lean` and companion modules)

[MathFinLib](https://github.com/formal-applied-math/mathfinlib) is pinned at `d8ce8e5fcb7e7a22e44f333b457789a32c0b8bd0` (Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, the same Mathlib revision as this project). Its build pulls `MathFinLib`, `BrownianMotion`, `LeanArchitect`, `subverso`, and `checkdecls`; the first build compiles these dependencies.

`RoughLogSV/Stochastic.lean` currently proves the following paper-aligned stochastic-calculus ingredients (all axiom-audited against the same three standard axioms):

- `exists_two_brownian_family`: filtered probability space with two independent continuous Brownian motions (`W^{(0)}, W^{(1)}`).
- `fractionalKernel_isVolterraKernel`: MathFinLib `IsVolterraKernel` for `t^(H−1/2)/Γ(H+1/2)`, `0 < H ≤ 1/2`.
- `girsanov_continuous_density`: continuous-density Girsanov theorem with predictability and local boundedness discharged from continuous adaptedness (Step 1 engine).
- `doleans_dade_supermartingale_bound` and `stochasticExp_integral_le_one`: the Doléans–Dade Fatou bound Eq. (15) and `E[exp(M_T − ⟨M⟩_T/2)] ≤ 1` for a continuous local martingale `M` with bracket `⟨M⟩` (Step 3.3 and Step 1 supermartingale estimate).
- `step1_brownian_integral_exponential_le_one`: for a continuous pathwise square-integrable integrand `σ`, `E[exp(∫₀ᵀ σ dB − ½∫₀ᵀ σ² ds)] ≤ 1` (the step-1 estimate `E_Q[S_T] ≤ S_0` for `S/S_0 = ℰ(∫σ dW)`).
- `step1_share_measure_tilt`: the share-measure tilt assuming `E[exp(∫₀ᵀσ dB − ½∫₀ᵀσ² ds)] = 1`: the density measure is a probability measure and `B_t − ∫₀^{t∧T}σ_s ds` is a Brownian motion of the same filtration.
- `step1_constant_drift_tilt`: for constant `M`, `exp(M B_T − ½M² T)·Q` is a probability measure and `B_t − M·min(t,T)` is a Brownian motion under it (the quadratic-step Cameron–Martin tilt).
- `step2_test_function_differential` and `step2_test_function_ibp`: MathFinLib Itô-formula/IBP for the test function `φ(t) = (T − t)²`: `d((T−t)²Z_t) = (T−t)²dZ_t − 2(T−t)Z_t dt`, hence `∫₀ᵀ φ dZ = 2∫₀ᵀ (T−u)Z_u du` for `Z₀ = 0`.

The companion modules formalize the remaining analytic bridges:

- **`RoughLogSV/Girsanov.lean`**: `step1_multi_driver_share_measure_tilt` (two-driver share-measure tilt: `(B⁰ − ∫σ, B¹)` is a Brownian family under the density measure) and `step1_multi_driver_linear_combination` (unit linear combinations with drift `−a∫σ`).
- **`RoughLogSV/Invariance.lean`**: `localItoMod_ae_eq_of_absolutelyContinuous`, `isVolterraSolution_of_localItoMod_ae_eq`, and `isVolterraSolution_of_absolutelyContinuous_sameDriver_of_continuous` (Volterra-solution invariance under equivalent measures and continuous/bounded coefficients).
- **`RoughLogSV/Resolvent.lean`**: `intervalIntegral_triangle_swap`, `resolvent_beta_integral_eq`, `deterministic_resolvent_weight_identity`, and `ModelParams.resolvent_weight_identity` (Step 2 deterministic Fubini reduction to the `W₂` weight).
- **`RoughLogSV/Assembly.lean`**: horizon conversion `p.T ↔ horizon p : ℝ≥0`, `timeMeasure ↔ intervalIntegral`, and the `W₂`/`leadingTerm` bridges.
- **`RoughLogSV/ItoShift.lean`**: local-Itô drift-shift identities `localItoMod_eq_add_of_integralOperator`, `localItoMod_sub_driftPath`, and the model specializations `shareIto_of_locallyBounded`, `constIto_of_locallyBounded`.
- **`RoughLogSV/Classical.lean`**: discharges `RoughVolterraBridge` at `H = 1/2` (`classicalBridge`) and proves `conjecture_4_5_classical` with no bridge parameter.
- **`RoughLogSV/Singular/Shift.lean`**: `singular_shareIto` and `singular_constIto`, the singular-kernel local-Itô shift theorems for the share and constant-drift tilts.
- **`RoughLogSV/Singular/Fubini.lean`**: fractional-kernel Beta/resolvent reduction and the `resolventZ` bridge construction at `H < 1/2`.
- **`RoughLogSV/Singular/NoSimultaneous.lean`**: removes the simultaneous-in-time Volterra equation assumption and reduces the singular step to per-time equations plus a stochastic convolution identity.
- **`RoughLogSV/Singular/ConvolvedMeasurable.lean`** and **`RoughLogSV/Singular/ConvolvedVersion.lean`**: construct a jointly measurable global version of `convolvedMartingale` by stopping at `volterraExit` levels.
- **`RoughLogSV/Singular/Convolution.lean`**: proves the unbounded singular stochastic-Fubini identity `stochasticConvolutionIdentityVersion` (and its bounded-process helpers) with no boundedness assumption on the state.
- **`RoughLogSV/Singular/VersionNoSim.lean`**, **`RoughLogSV/Singular/ResolventVersion.lean`**, **`RoughLogSV/Singular/Bridge.lean`**, and **`RoughLogSV/Singular/Final.lean`**: assemble the version-based resolvent inversion, construct `singularBridge`, and prove `conjecture_4_5_all : ∫ ω, M.priceDensity ω ∂M.μ < 1` for all `0 < H ≤ 1/2` with no `RoughVolterraBridge` parameter.

**Formalization boundary.** The model `RoughVolterraModel` includes the paper's assumption that a continuous non-negative solution of the Volterra equation exists. Lean proves `conjecture_4_5_all` for every such model without bridge parameters, but global existence, uniqueness, and non-negativity of the solution are not proved in Lean. The general completely monotone-kernel theorem `general_kernel_theorem_3` is likewise stated under the standing assumption of a continuous global non-negative solution; in Lean it remains conditional on the abstract `GeneralVolterraMartingaleInterface`, which packages the continuous-time stochastic reduction, and the Gripenberg first-kind resolvent existence theorem is not formalized.

### Optional continuity criterion for Corollary 4

[`RoughLogSVContinuity`](RoughLogSVContinuity/README.md) (contributions by Wei Wang) studies the continuous-solution assumption in Corollary 4 in the strict local martingale regime. For a non-zero completely monotone kernel $`K \in L^2_{\mathrm{loc}}`$, put

$$
I(K)=\int_1^\infty \sqrt{\int_0^{e^{-x^2}}K(s)^2\,\mathrm{d}s}\,\mathrm{d}x.
$$

With continuous two-component Brownian noise, null sets in $`\mathcal F_0`$, and $`\sigma_0,\theta>0`$, $`\kappa_1,\kappa_2,\varepsilon\ge0`$, $`\beta>\kappa_2`$, the volatility equation has a global continuous adapted solution iff $`I(K)<\infty`$ (`Entropy.continuous_iff_integral`). Adding the price equation, $`B(0)=0`$, and $`S_0>0`$, the full system is well posed iff $`I(K)<\infty`$ (`Entropy.equation_one_iff_integral`), with non-negative volatility, positive price, pathwise uniqueness, and $`\mathbb E[S_T]<S_0`$.

The logarithmic condition $`\int_0^h K(s)^2\,\mathrm{d}s \log(1/h)\to0`$ is necessary but not sufficient: an explicit completely monotone kernel satisfies it and still has no continuous solution, even when $`\varepsilon=0`$. There are also well-posed kernels outside all positive power bounds and outside every $`L^q(0,1)`$ with $`q>2`$.

The weighted condition $`J(K)=\int_0^1 |K(t)|/\sqrt{t}\,\mathrm{d}t<\infty`$ is equivalent to Hamaguchi's spectral weight condition. The integral criterion implies $`J(K)<\infty`$, and in the completely monotone class $`J(K)<\infty`$ implies local square integrability. The same counterexample has finite $`J(K)`$ and satisfies the logarithmic limit, yet fails the integral test. For dominated local-$`L^2`$ approximations $`K_n\to K`$, the full system is well posed for $`K`$ iff $`\sup_n I(K_n)<\infty`$; truncating the counterexample gives well-posed finite mixtures with $`I(K_n)\to\infty`$. The criterion concerns continuous adapted solutions only and does not cover weak or time-integrable solutions, $`\beta\le\kappa_2`$, or general sign-changing kernels. Run `lake build RoughLogSVContinuity` to check this opt-in target; the CI workflow builds and audits all 16 main results.

**Proof route.** The dyadic decomposition of $`I(K)`$ converts the integral test into a shell-sum condition. Necessity uses localized exponential weights on nested time intervals and a Fatou estimate for the adapted multiplier; it does not assume the stochastic integral is conditionally Gaussian given the multiplier. Sufficiency regularizes the kernel, controls stopped increments and exits, and passes to a continuous solution by a Cauchy argument. The counterexample, weighted criterion, and dominated-truncation statements above are proved in the linked target; see [`RoughLogSVContinuity/README.md`](RoughLogSVContinuity/README.md) for the full proof steps and declaration links.

### Limitations and Future Directions

The following limitations concern the original proof targets. The optional extension above treats existence and nonnegativity in its stated parameter range.

- **Model existence and positivity.** MathFinLib's `exists_isVolterraSolution_of_isLipschitzCoeff` covers globally Lipschitz coefficients. The paper's drift `(κ₁ + κ₂ x)(θ − x)` is quadratic when `κ₂ > 0`, and the fractional kernel is singular when `H < 1/2`. A zero-model-assumption version requires local-Lipschitz truncation, stopping or no-explosion estimates, and a positivity argument, followed by an assembly `∀ p : ModelParams, ∃ M : RoughVolterraModel p`. This is the main formalization gap.
- **General completely monotone kernels.** In `RoughLogSVConjecture45.lean`, the general theorem remains conditional on `GeneralVolterraMartingaleInterface` and the standing continuous global non-negative solution assumption; the Gripenberg–Londen–Staffans theorem is not formalized in full. In `RoughLogSVContinuity`, Theorem 3 and Corollary 4 are proved directly from a supplied solution, and first-kind resolvent existence is formalized for decreasing kernels; uniqueness for general sign-changing resolvents is not formalized. The continuous-solution criterion covers the stated `θ > 0, ε ≥ 0, β > κ₂` regime and does not cover weak/time-integrable solutions.
- **Martingality boundary.** The sufficiency half of Corollary 2 (true martingality when `κ₂ ≥ β`), including the classical `H = 1/2` endpoint, rests on cited results and is not formalized separately. The Lean theorem proves the necessity direction `β > κ₂ ⇒ E[S_T] < S₀`.
- **Scope of the stochastic method.** The proof of Theorem 3 uses `L ≥ 0` and `σ ≥ 0`. The present proof does not cover kernels with sign-changing first-kind resolvents or volatility diffusions growing faster than the square root of the tilted quadratic drift; total-variation bounds can still control the endpoint tail, but a pointwise main-interval bound requires additional conditions. Almost-sure strict positivity of `σ` for `H < 1/2` and the stationary distribution remain open.
- **Numerical evidence.** Tables 2 and 3 report finite-parameter evaluations of the displayed bounds at the stated benchmark values, rounded to three significant figures. They illustrate the sign and size of the contradiction margin; they are not interval-arithmetic certificates and do not exhaust the admissible parameter range. Certified interval arithmetic and wider parameter scans are natural next steps.
- **Boundary and low-dimensional cases.** The paper notes extensions to `σ₀ = 0` with `c₀ > 0` and to `c₀ < 0` by shrinking `t ∈ (0, T]`; these extensions are not formalized as separate Lean theorems. The Lean parameter structure is slightly more general than the paper in allowing `θ ≥ 0` and not restricting the sign of `ε`; these weaker hypotheses do not affect the necessity conclusion.

### Building & Regenerating Figures Locally

```bash
lake exe cache get   # if fetching Mathlib cache for the first time
lake build
lake build RoughLogSVContinuity   # optional continuity-criterion target

# Regenerate vector figures in paper/figures.typ
python scripts/generate_figures.py
```

## Peer Review Guide for Agents

This section is for automated reviewers and research agents. A review must evaluate the mathematical claim, the paper, and the Lean formalization separately; unless the task explicitly asks for changes, keep the review read-only.

**Ground truth.**

- Formal targets: `RoughLogSVSingularFinal.conjecture_4_5_all` (fractional kernels, `0 < H ≤ 1/2`) and `RoughLogSVConjecture45.general_kernel_theorem_3` (general completely monotone kernels, conditional on `GeneralVolterraMartingaleInterface`). The optional target is `RoughLogSVContinuity`; see [`RoughLogSVContinuity/README.md`](RoughLogSVContinuity/README.md).
- Scope is fixed by the Lean statements and by the standing assumptions in "Lean 4 Formalization & Verification Scope" and "Limitations and Future Directions": `RoughVolterraModel` assumes a continuous global non-negative solution; `GeneralVolterraMartingaleInterface` is not discharged unconditionally; `RoughLogSVContinuity` covers continuous adapted solutions only. Do not report disclosed assumptions as hidden assumptions; do report any mismatch among a Lean statement, the paper, and the README.
- The Left to Solve entry is a different Lean proposition, not an equivalent import; see "Priority, version history, and the Left to Solve formalization".

**Required checks (read-only).**

1. Inspect the changed diff and read the corresponding statements and surrounding proof sections in the paper and Lean.
2. Run the source hygiene scan: `python3 scripts/check_lean_hygiene.py` (on Windows, `python scripts/check_lean_hygiene.py`). This is a source gate, not a kernel proof audit.
3. In a clean environment with the pinned toolchain, run `lake build` and `lake build RoughLogSVContinuity`. Never run concurrent Lake write/build jobs in the same `.lake` directory. Confirm exit code 0 and confirm that the `#print axioms` output uses only `[propext, Classical.choice, Quot.sound]`.
4. For documentation changes, compile both Typst papers from `paper/` and check that README and paper definitions, formulas, links, and numerical tables agree. Do not edit generated PDFs by hand.
5. If a command cannot run, say so explicitly and distinguish static inspection from executed verification.

**What to verify.**

- Statement fidelity: each Lean declaration's hypotheses and conclusion match the paper and README; check `H`, `ε`, `θ`, `κ_i`, `β`, `σ_0`, the horizon, nonnegativity, and measure-theoretic conventions.
- Non-vacuity: inspect `NonVacuityChecks` and interface consistency; confirm the standing assumptions are mutually compatible and not silently contradictory.
- Proof integrity: no executable `sorry`/`admit`, added axioms, `opaque`, `unsafe`, `native_decide`, or compiler-trust loopholes; `conjecture_4_5_all` contains no hidden bridge parameters; cited external theorems are actually applicable.
- Boundary claims: distinguish proved necessity from cited sufficiency (`Corollary 2`), and distinguish the optional continuity criterion from the main theorem; check disclosed limitations before reporting a gap.
- Documentation consistency: mathematical formulas, numerical tables, citations, and the Left to Solve comparison agree with the implementation; do not assert priority or external facts unsupported by the repository or its links.

**Report format.**

Use severity labels `blocking`, `major`, `minor`, and `question`. For each finding, give `path:line`, the challenged claim or command, minimal evidence or reproduction steps, and the smallest corrective action. State which checks you actually ran and their exit statuses; mark unchecked items as `not checked` rather than implying success. Do not weaken a theorem, add an axiom, or remove a boundary statement just to make a check pass.

## Priority, version history, and the Left to Solve formalization

Initial commit `c7079bf` (27 November 2026) already contained the paper's four main proof steps: the share-measure reduction, the constant-drift Cameron–Martin tilt, the first-kind resolvent with quadratic test function, and the Doléans–Dade supermartingale contradiction.

The same source conjecture has a separate formalization on Left to Solve, under the problem ID [`finance-rough-volatility-strict-martingale`](https://lefttosolve.com/p/finance-rough-volatility-strict-martingale). The public record shows that a proof by [`@Pampasgras`](https://github.com/Pampasgras) was merged in [PR #369937](https://github.com/lefttosolve2/open-math-agents/pull/369937) on 25 December 2026, and the problem page currently marks the proof as accepted while the formal statement is being verified. This repository has not independently re-checked or recompiled that proof.

The two formalizations target the same mathematical statement for the fractional kernel with `0 < H < 1/2`, but they are not the same Lean proposition:

- The Left to Solve statement uses its own `IsBrownianPair`, `IsItoIntegral`, `IsVolatility`, and `IsPrice` definitions on an arbitrary filtered probability space. It restricts to `0 < H < 1/2` and `ε > 0`; its `main` quantifies over every `T > 0` and concludes `∫⁻ ω, ENNReal.ofReal (S T ω) ∂P < ENNReal.ofReal S₀`.
- This repository uses `ModelParams` and `RoughVolterraModel` with MathFinLib Brownian families and local Itô integrals. `conjecture_4_5_all` concludes `∫ ω, M.priceDensity ω ∂M.μ < 1` at the fixed horizon `p.T`; it covers `H ≤ 1/2`, leaves the sign of `ε` unrestricted in Lean (the paper assumes `ε ≥ 0`), and adds a separate general completely monotone-kernel theorem.
- The accepted Left to Solve proof uses a time-averaged Volterra equation, finite Riemann sums, an exponential inequality, and a drift-transfer argument. This repository's proof uses the share-measure tilt, the constant-drift tilt, first-kind resolvents, and a Doléans–Dade estimate.

Consequently, this repository's Lean development cannot be dropped into `proofs/finance-rough-volatility-strict-martingale.lean` as a replacement proof. It has not been submitted to that entry, and the existing accepted proof remains a separate formalization. Git timestamps alone do not settle priority; the verified facts here are the commit history and the public Left to Solve record.

## Repository Structure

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

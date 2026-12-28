# A continuity criterion for Equation (1) with completely monotone kernels

Contributed by **Wei Wang**, with assistance from OpenAI Codex.

Theorem 3 and Corollary 4 assume a continuous nonnegative solution. This extension studies when that assumption holds for Corollary 4. It uses the repository's pinned Lean and MathFinLib versions. It leaves the paper and the existing proof targets unchanged.

## Result

Let $K$ be nonzero and completely monotone on $(0,\infty)$, with $K\in L^2(0,T)$ for every finite $T>0$. Put

$$
E(h)=\int_0^h K(s)^2\,ds,\qquad I(K)=\int_1^\infty\sqrt{E(e^{-x^2})}\,dx .
$$

For the parameters $\sigma_0,\theta>0$, $\kappa_1,\kappa_2,\epsilon\ge 0$ and $\beta>\kappa_2$, the volatility equation

$$
\begin{aligned}
\sigma_t={}&\sigma_0+\int_0^t K(t-s)(\kappa_1+\kappa_2\sigma_s)(\theta-\sigma_s)\,ds\\
&+\int_0^t K(t-s)\beta\sigma_s\,dB^0_s
+\int_0^t K(t-s)\epsilon\sigma_s\,dB^1_s
\end{aligned}
$$

**has a global continuous adapted solution if and only if $I(K)<\infty$.** No power bound at zero, sign restriction on the candidate solution or a priori moment bound on that solution is imposed.

The theorem fixes a filtered probability space supporting a Brownian family with two continuous components and assumes that the initial filtration contains the null sets. The equations hold almost surely at each deterministic time. The local Itô integrals are those of MathFinLib. The full system also assumes $S_0>0$ and Brownian paths starting at zero. In this parameter regime the solution is pathwise unique, volatility is nonnegative and the price is a positive strict local martingale with $\mathbb E[S_T]<S_0$ for every $T>0$.

The criterion concerns continuous solutions. It makes no assertion that time-integrable weak solutions fail to exist. The equivalence does not cover arbitrary kernels in Theorem 3 or the complementary regime $\beta\le\kappa_2$.

## Check the statements

From the repository root, after the usual dependency setup, run

~~~sh
lake build RoughLogSVContinuity
lake env lean RoughLogSVContinuity.lean
~~~

The target is opt-in. The [entry module](../RoughLogSVContinuity.lean) prints the axioms of seven results. Each should use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

| Lean declaration | What to check |
| --- | --- |
| [Entropy.continuous_iff_integral](Entropy/EntropyResults.lean) | Equivalence for volatility alone. Follow [HasVol](Criterion/WellIff.lean), [SignedEquation](Regular/RGSign.lean) and [IntegralTest](Entropy/IntegralTest.lean). |
| [Entropy.equation_one_iff_integral](Entropy/EntropyResults.lean) | Equivalence for the full system, with [WellPosed](Regular/RGResults.lean), [Model and Strict](CompletelyMonotone/CorollaryFour.lean). |
| [Entropy.log_iff](Entropy/TailEquivalence.lean) and [Entropy.integral_stronger](Entropy/EntropyResults.lean) | The integral implies the one-scale logarithmic limit. |
| [Entropy.gap](Entropy/EntropyResults.lean) and [Entropy.Example.counterexample](Entropy/Counterexample.lean) | A specific kernel satisfies the logarithmic limit but admits no continuous solution. |
| [Entropy.realized](Entropy/EntropyResults.lean) | A single Brownian space witnesses both the counterexample and a solvable kernel outside all positive power bounds. |

Both sides of the main Lean equivalence explicitly record local square integrability. This avoids treating the value of a totalized integral on a nonintegrable input as evidence for the test.

## Proof guide

1. **Separate the scales.** Write $r_n=2^{-32\cdot 4^n}$. [IntegralTest](Entropy/IntegralTest.lean) uses monotonicity and dyadic integration to replace $I(K)<\infty$ by $\sum_n2^n\sqrt{E(r_n)}<\infty$. [EntropySum](Entropy/EntropySum.lean) relates this to summability of the corresponding disjoint shells.
2. **Necessity.** A continuous solution started at $\sigma_0>0$ stays between $\sigma_0/2$ and $3\sigma_0/2$ for a short time with high probability. [Reach](Entropy/Reach.lean), [Reward](Entropy/Reward.lean) and [Dual](Entropy/Dual.lean) use localized exponential weights and nested time intervals to bound the cumulative shell contributions. This argument handles the adapted multiplier directly. It does not assume that the stochastic integral is Gaussian conditional on that multiplier.
3. **Sufficiency.** [ShiftExist](Entropy/ShiftExist.lean) starts with regular kernels $K(t+1/(m+1))$. [ChainUpper](Entropy/ChainUpper.lean) controls stopped noise increments. [UniformSecond](Entropy/UniformSecond.lean) and [NoExit](Entropy/NoExit.lean) control exits uniformly. [CauchySV](Entropy/CauchySV.lean) and [SolveLimit](Entropy/SolveLimit.lean) yield a continuous limit solving the equation on the given space.
4. **Full system.** [WellIff](Criterion/WellIff.lean) connects the volatility equation to the price process. [RGResults](Regular/RGResults.lean) supplies the positivity, uniqueness and price results used here. These modules depend on the earlier stochastic estimates, the resolvent argument and the completely monotone kernel construction. The two imported upstream modules are used in place, without vendoring older copies.

## Why the logarithmic limit is insufficient

For $n\ge0$ put $\lambda_n=1/r_n$ and $b_n=2^{-n}/(n+1)$. The [example](Entropy/ExampleCM.lean) is a positive atomic Laplace transform. Its [series representation](Entropy/AtomEnergy.lean) is

$$
K_*(t)=2e\sum_{n\ge0}b_n\sqrt{1+\lambda_n}\,e^{-\lambda_nt},\qquad t>0.
$$

[ExampleLower](Entropy/ExampleLower.lean) and [ExampleEnergy](Entropy/ExampleEnergy.lean) give

$$
b_n^2\le E_*(r_n)-E_*(r_{n+1}),\qquad
\sqrt{E_*(r_n)}\le 16e\,b_n.
$$

The upper bound yields $E_*(h)\log(1/h)\to0$ by bracketing $h$ between consecutive radii. The lower bound forces the scale sum to dominate the harmonic series. The kernel is completely monotone and locally square integrable, yet there is no global continuous adapted solution, including when $\epsilon=0$. This does not contradict the conditional statement of Corollary 4.

**Additional observation outside the Lean statements.** The same kernel satisfies the kernel integrability assumption in [Hamaguchi, Assumption 1](https://arxiv.org/pdf/2310.16030#page=5). Its representing measure has weighted mass $2e\sum_n b_n\sqrt{1+1/\lambda_n}<\infty$ for the weight $\min(1,\lambda^{-1/2})$. The solution concept and coefficient assumptions of that paper differ from those here.

## Context and attribution

The integral has the classical Gaussian continuity form after the change of variables $h=e^{-x^2}$. See [Marcus and Shepp (1970), Sections 1, 3 and 4](https://doi.org/10.1090/S0002-9947-1970-0264749-1) and [Gulisashvili, Lemma 2.3 and Theorem 3.4](https://arxiv.org/pdf/2002.05143#page=5). The nonlinear equation considered here is related to [Sepp and Rakhmonov, Theorem 2.2](https://arxiv.org/pdf/2611.32791#page=5), which treats the fractional and finite exponential cases.

Four files adapt estimates from [MathFinLib's VolterraExistence](https://github.com/formal-applied-math/mathfinlib/blob/d8ce8e5fcb7e7a22e44f333b457789a32c0b8bd0/MathFinLib/Probability/Brownian/SDE/VolterraExistence.lean). See the notices in [MFStopped](Ito/MFStopped.lean), [RGContraction](Regular/RGContraction.lean), [RGStep](Regular/RGStep.lean) and [TwoStopped](Entropy/TwoStopped.lean), and the accompanying [Apache 2.0 license](LICENSE-MathFinLib).

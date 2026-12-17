# The prophet secretary constant exceeds every non-adaptive guarantee

[![Lean CI](https://github.com/abenenson/prophet-secretary/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/abenenson/prophet-secretary/actions/workflows/lean.yml) [![Release](https://img.shields.io/github/v/release/abenenson/prophet-secretary)](https://github.com/abenenson/prophet-secretary/releases/latest)

The unrestricted prophet secretary constant C exceeds the best first-eligible
guarantee on finite supports. We prove **`c_first` + 10⁻¹¹ ≤ C**.
The proof compares the worst cases directly, without using the value of C.
Every refereed lower-bound algorithm in Table 1 of the paper is first-eligible,
so none of them guarantees C.

The **cost of forgetting** arises even when the rule knows every distribution
and sees the current arrival slot, buyer identity and offer value. It forgets
only which buyers have already arrived and what they offered. A first-eligible
rule can use any acceptance test on the information it sees, and can randomize
over tests separately for each instance.

On one explicit instance with a sure offer and 100 million independent
competitors, every non-adaptive rule earns at most 1439538050/1992992225
(< 0.722299883) times the expected maximum. The adaptive optimum earns
at least 0.722716 times that same benchmark. On this instance the advantage
over every table and mixture exceeds 0.000416 times the expected maximum.

On finite supports the best non-adaptive guarantee satisfies 0.720 ≤ `c_first` < 0.722260.
This strict upper bound uses a different finite witness and padding.
Lean 4 checks the proofs and finite certificates.

[Paper (PDF)](paper/prophet-secretary-adaptivity.pdf) · [LaTeX source](paper/prophet-secretary-adaptivity.tex)

Independent nonnegative offers with known laws arrive in uniformly random order.
The payoff is linear and known. The seller earns the accepted value or zero if no offer is taken.
On each arrival the decision maker sees the identity and value, remembers the
full rejected history, and may stop once. C (`c_adaptive`) is the infimum, over instances with
a positive and finite benchmark, of the optimal expected payoff divided by the
expected largest offer. No density or boundedness assumption is made, and only
the expected maximum must be finite. The finite-support infimum is C_fin (`c_finite`).
The one-sure-offer Poisson benchmark is C_P (`c_poisson`).

| Result | Statement | Lean |
| --- | --- | --- |
| Uniform separation | c_first + 10⁻¹¹ ≤ C | [`c_first_add_mul_prophet_le_online`, `General.c_first_add_mul_prophet_le_online`, `c_first_add_le_c_finite`, `c_first_add_le_c_adaptive`](ProphetSeparation/WindowStrong/Result.lean) |
| First-eligible upper bound | c_first < 0.722260 | [`c_first_lt_sharp`, `Sharp.date_payment`](ProphetSeparation/Sharp/Result.lean), [`Sharp.benchmark`](ProphetSeparation/Sharp/Benchmark.lean) |
| Eight-price bound and calibration | 0.720 ≤ c_first ≤ 1439538050/1992992225 < 0.722299883 | [`calibrated_first`, `c_first_ge_720`](ProphetSeparation/Calibration/Result.lean), [`c_first_bound`, `c_first_lt`](ProphetSeparation/First.lean) |
| Positions and dates agree | same best worst-case guarantee | [`Date.equivalence`](ProphetSeparation/Date/Padding.lean) |
| First-eligible wall | every first-eligible rule and mixture earns < 0.722299883 · prophet on one instance | [`Barrier.Example.payment`, `Barrier.Example.benchmark`, `first_eligible_barrier`, `first_eligible_barrier_mixture`](ProphetSeparation/Barrier/Result.lean) |
| Adaptive advantage | OPT ≥ 0.722716 · prophet on that instance, gap > 0.000416 · prophet and > 0.000829 absolute, including mixtures | [`adaptive_lower`, `conflict`, `conflict_absolute_mixture`, `adaptive_separation_mixture`](ProphetSeparation/Conflict/Result.lean) |
| Pure tables suffice | every mixture is matched or exceeded by one table | [`pure_dominates`](ProphetSeparation/First.lean) |
| Lower bound | 0.720 ≤ C | [`c_adaptive_ge_720`](ProphetSeparation/Calibration/Result.lean), [`calibrated_general`](ProphetSeparation/Guarantees.lean) |
| Finite and general laws agree | C = C_fin | [`c_adaptive_eq_c_finite`](ProphetSeparation/Dyadic.lean) |
| Upper bound | C < 0.722635386 | [`finite_ceiling`](ProphetSeparation/Upper/Ceiling.lean), [`c_adaptive_lt`](ProphetSeparation/Guarantees.lean) |
| One sure offer and a Poisson stream | C_P ≤ 0.722635386 | [`poisson_ceiling`](ProphetSeparation/Upper/Ceiling.lean) |

The elementary clock bound 1 − 1/e appears in [`Clock.classical_bound`](ProphetSeparation/Balance.lean)
and [`Date.classical_le_c_first`](ProphetSeparation/Date/Windows.lean). The best refereed bounds are
0.688 ≤ C ([Chen, Huang, Li and Tang, SODA 2025](https://doi.org/10.1137/1.9781611978322.42))
and C < 0.7254 ([Bubna and Chiplunkar, EC 2023](https://doi.org/10.1145/3580507.3597687)).

[The verification index](Verify.lean) includes the supporting lemmas for these results.

## Concurrent work

[Banerjee, Jiang and Munagala, Theorem 3](https://arxiv.org/abs/2612.18802v1)
study randomized tests on position, label and value under adversarial order
and arbitrary nondecreasing utility. These tests cannot guarantee a constant
fraction of the informed player's excess gain above 1/2. We compare full
payoff ratios in uniformly random order with a known linear payoff.

[Singhal, §1 and Theorem 1.1](https://arxiv.org/abs/2612.26657v1) observes that
with one constant offer and i.i.d. rivals, the player can track whether that offer
has appeared and how many draws remain. Singhal reports that this family preserves the
adaptive infimum. Our proof of `c_first` + 10⁻¹¹ ≤ C compares worst cases over the
full class of position, label and value tests without using the value of C.
The proofs share several ideas. Singhal converts rare prizes to a running
reward (§2.2), derives exact selection probabilities and mean stopping time
in an extremal game (Lemma 4.3), and reserves a final interval for a
distinguished offer in the argument leading to Corollary 8.6. Our proof
caps the offers and constructs exact credits for finite mixtures of date
rules (Theorem 10). The one-constant, i.i.d. witness for Theorem 4 has
ratio below 0.722635386, supplying the numerical bound below 0.72263539
used in Singhal's Theorem 1.1.

**Conditional numerical comparison.** Singhal’s main theorem and the
[companion, Theorem 1.1](https://arxiv.org/src/2612.26657v1) together
report C ≈ 0.72263538268. Rounding down to 0.722635375 and using the
strict Lean upper bound gives C − `c_first` > 0.000375375 conditionally.
If Li, Liang and Ye’s Theorem C.1 holds, our padding argument below
gives `c_first` ≤ 0.72228181115. Combining this conditional deduction
with Singhal’s reported lower bound gives a gap of at least 0.00035356385.

In the **bounded sparse one-special-item benchmark** of
[Li, Liang and Ye, Appendix C, Theorem C.1](https://arxiv.org/pdf/2612.24472v1#page=44),
Γₛ is the asymptotic single-threshold guarantee. Their upper bound covers
arbitrary preassigned tests of identity,
value and independent clock, with independent coins but no position or history.
If their bound holds, rounding and [the padding theorem](ProphetSeparation/Date/Padding.lean)
give `c_first` ≤ Γₛ ≤ 0.72228181115. This conditional deduction lies
outside Lean. In the other direction, Lean proves `c_first` < 0.722260.
With the external lower bound Γₛ ≥ 0.72228181114 reported in Theorem 2.1
and Appendix C, which we do not formalize, this implies `c_first` < Γₛ.
Subject to that bound, the bounded-sparse one-special-item benchmark Γₛ
does not reduce general non-adaptive prophet secretary.
Their Remark 2.7 and Theorem C.1 give the closest analogue of Theorem 3,
an asymptotic gap of about 0.00035 between adaptive and preassigned rules.
Theorem 3 gives kernel-checked bounds for one finite instance against
all positional tables and mixtures, without padding or asymptotic error.

[Singhal, Corollary 13.1](https://arxiv.org/pdf/2612.26657v1#page=123) reports
finite approximations to C with one constant and i.i.d. rivals.
[Li, Liang and Ye, Theorem 2.4](https://arxiv.org/pdf/2612.24472v1#page=6)
characterize the asymptotic optimum in that model. Their Remark 2.6 gives
C ≤ 0.7226353844. Singhal’s companion (Lemmas 2.2 and 2.4,
Corollary 3.3) reports the Poisson equality in conjunction with the main paper.
We ask for an independent proof or a formal comparison of the two definitions.

## Related formalizations

The [v1 source archive](https://arxiv.org/src/2612.26657v1) includes the main
result in Sharp.PS and the Poisson reduction and ratio in Sharp.IID. We cite
the archive as reported and make no claim about an independent build.

## The model

[Model](ProphetSeparation/Model.lean) defines the finite game. The next identity is uniform
among those that remain, and its value is then drawn from its law. A policy sees the
rejected history, the current identity and the current value. The Bellman recursion
defines `online`, and the prophet benchmark is the expected maximum.
[General](ProphetSeparation/General.lean) treats arbitrary laws. It proves that the Bellman
value equals the supremum over admissible (Borel) policies and that a threshold policy
attains it. [Embedding](ProphetSeparation/Embedding.lean) and [Dyadic](ProphetSeparation/Dyadic.lean)
give `c_adaptive_eq_c_finite` by truncation and dyadic rounding.

A first-eligible rule fixes in advance which positions, identities and values it accepts,
and takes the first arrival that passes. Mixtures may use any independent seed
on a probability space, with the expected reward of the chosen table integrable
as a function of the seed. The laws are known, so the mixture may be chosen separately
for each instance. A deterministic table attains the best payoff on each
finite-support instance ([`exists_best_table`](ProphetSeparation/First.lean)).
[`c_first`](ProphetSeparation/First.lean) is the supremum over these
strategies of their worst-case ratios on finite supports with positive benchmark.

## The lower bounds

Fix an offline rule that selects one offer. Activation windows credit every type exactly
c times its conditional probability of being selected. A monotone fixed point gives the
windows ([FixedPoint](ProphetSeparation/FixedPoint.lean)). Correia describes a
related construction using coupled clocks (§3.1).
[Soundness](ProphetSeparation/Soundness.lean) compares the credited payment directly with
the Bellman value. The guarantee then holds as soon as a scalar clock reaches c in unit time
([Balance](ProphetSeparation/Balance.lean)).

Following Lemmarc, [Lemma 2](https://doi.org/10.5281/zenodo.25260926), we calibrate
final acceptance intervals for the [0.720 bound](ProphetSeparation/Calibration/Result.lean).
We adapt the residual secant, common deficit, rank (1−p)w, increment
comparison and column allocation from §§3.1–4 and Lemma 3 (CC BY 4.0).
We retune the tariff and residual rows for a single stage and recompute
the polygons and segment bounds. A fixed priority order breaks ties for the maximum. The proof bounds the time needed by
the resulting clock using a kernel-checked certificate on a 64 × 64 grid with 128
deficit columns. The lower bound on availability exceeds the upper bound on cost by 25094880 / 10¹².
The [clock windows](ProphetSeparation/Date/Windows.lean) yield a first-eligible date
rule, which transfers to a single table of positions on each finite-support instance.
The Bellman optimum dominates this table. [Dyadic approximation](ProphetSeparation/Dyadic.lean)
extends the Bellman guarantee to general laws with finite expected maximum.

## The upper bound and the wall

The witness has one sure offer of 0.82195529, a trillion identical competitors with 512
intermediate prices, and a jackpot of size 10²⁴ with probability 1/(NK) per competitor
(N = 10¹² and K = 10²⁴).
[Homogeneous](ProphetSeparation/Upper/Homogeneous.lean) reduces its Bellman recursion to
two scalar recursions. Piecewise cubic upper functions ([Cubic](ProphetSeparation/Upper/Cubic.lean),
[Path](ProphetSeparation/Upper/Path.lean)) bound these recursions and the Poisson recursion of
[Poisson](ProphetSeparation/Upper/Poisson.lean) at the same time.

The [Barrier](ProphetSeparation/Barrier/Result.lean) instance has one sure offer of 0.822 and
100 million competitors with eight intermediate prices and a jackpot. Every first-eligible
rule earns at most 1.43953805. An adaptive policy can remember whether the sure offer
has passed and use a different price threshold in each case, as in the two-state schedules
of Zenodo 25213527 (Theorem 3). The
[13-run calculation](ProphetSeparation/Conflict/Adaptive.lean) bounds the adaptive optimum
below by 1.440367764, composing affine lower maps over all 100 million steps in exact
arithmetic.
The [expected maximum](ProphetSeparation/Conflict/Benchmark.lean) lies between 1.992992225
and 1.992992226.

For the strict upper bound on the best worst-case first-eligible guarantee
`c_first` on finite supports, the finite witness has
one sure offer, one additional named Bernoulli offer, and 100 million
ordinary labels with twelve intermediate prices and a rare jackpot.
Payment under any independent-date rule is at most 1.7531146 / 1.218,
and the expected maximum is at least 1.992827. Padding transfers the
bound to the worst-case positional guarantee. No Poisson limit is used.

## Uniform separation

The comparison of worst-case guarantees uses independent uniform arrival dates.
Every [date rule](ProphetSeparation/Date/Basic.lean) is matched or exceeded by a
[position rule](ProphetSeparation/Date/Position.lean). Conversely, padding with zero
offers and placing dates into bins recovers [every guarantee strictly below
`c_first`](ProphetSeparation/Date/Padding.lean). The equivalence concerns the
worst-case guarantees. A position rule on a given instance may use information
about the number of previous arrivals.

Normalize the expected maximum to one and suppose the adaptive value were at most
`c_first` + 10⁻¹¹. The proof derives a contradiction in four steps.

1. **Pay for waiting.** [Cap every offer](ProphetSeparation/Waiting/Cap.lean)
   at the adaptive value. The sum of the expected excesses becomes a waiting
   rate `d`. Stopping at time `t` earns the capped offer plus `d · t`, and
   expiry earns `d`. The [exchange argument](ProphetSeparation/Waiting/Exchange.lean)
   bounds the new Bellman value by the original one. The reach inequality
   and clipping comparison follow [Cristi and Zhang, p. 10, Lemmas 3.2–3.3](https://github.com/GO-EPFL/prophet-secretary-sample-complexity/tree/15314801cdb8bce54ba70d85003d3f7074edac44).
   Here the exchange argument allows arbitrary nonnegative label bonuses. Rescale so that the
   capped prophet value plus `d` is one.
2. **Bound regret.** [Exact credits](ProphetSeparation/Date/Thinning.lean)
   give a mixture of date rules. Conditional on each type, the mixture
   selects it with probability (`c_first` − 10⁻¹³) times its chance of
   winning offline. Its expected waiting time is at least `c_first` − 10⁻¹³.
   Together these bounds give [mean regret](ProphetSeparation/Waiting/Credits.lean)
   at most 1.01 · 10⁻¹¹.
   Choose one rule with small regret relative to its probability of reaching expiry.
3. **Find a frequent winner.** If every label won offline with probability at
   most 0.18, the [activation clock](ProphetSeparation/WindowStrong/Clock.lean)
   would give a rule earning at least 0.7224, above the bound of 0.7223.
   The proof then [identifies rival offers](ProphetSeparation/WindowStrong/Retained.lean)
   carrying enough of the remaining winning probability.
4. **Compare two histories.** A date rule makes the same decision on an offer
   whether a competing label has already passed or is still to come. The
   [continuation prices](ProphetSeparation/Waiting/Charge.lean) can put the
   offer on opposite sides of the acceptance threshold. The
   [loss](ProphetSeparation/WindowStrong/Right.lean) summed over the retained
   offers [exceeds the regret bound](ProphetSeparation/WindowStrong/Contradiction.lean)
   from step 2.

This proves the [uniform margin](ProphetSeparation/WindowStrong/Result.lean) on
finite supports. The same adaptive guarantee transfers to general laws.

## Use

The `prophet-secretary` repository provides the Lake package `prophet_separation`.
Its root module is `ProphetSeparation`.
For the finite game alone, import `ProphetSeparation.Model`. The umbrella
`ProphetSeparation` imports the certificates and all four main results.

The finite and general models use the same short names for the instance type
and payoff functions. The example opens only the general versions of those names.

Add the library to a Lake project as follows.

```toml
[[require]]
name = "prophet_separation"
git = "https://github.com/abenenson/prophet-secretary"
rev = "v1.0.0"
```

or, in a `lakefile.lean`,
`require prophet_separation from git "https://github.com/abenenson/prophet-secretary" @ "v1.0.0"`.
The toolchain and Mathlib revision must match `lean-toolchain` and `lake-manifest.json`.

```lean
module
import ProphetSeparation

open ProphetSeparation (c_first c_adaptive c_adaptive_ge_720 c_adaptive_lt
  c_first_ge_720 c_first_lt_sharp c_first_add_le_c_adaptive calibrated_general)
open ProphetSeparation.General (Instance prophet online c_first_add_mul_prophet_le_online)

example : (720 / 1000 : ℝ) ≤ c_adaptive ∧ c_adaptive < 722635386 / 10 ^ 9 :=
  ⟨c_adaptive_ge_720, c_adaptive_lt⟩

example : 720 / 1000 ≤ c_first ∧ c_first < 0.72226 ∧
    c_first + 1 / 10^11 ≤ c_adaptive :=
  ⟨c_first_ge_720, c_first_lt_sharp, c_first_add_le_c_adaptive⟩

example {n : ℕ} (hn : 0 < n) (I : Instance n) :
    (720 / 1000) * prophet I ≤ online I ∧
      (c_first + 1 / 10^11) * prophet I ≤ online I :=
  ⟨calibrated_general hn I, c_first_add_mul_prophet_le_online hn I⟩
```

## References

* Esfandiari, Hajiaghayi, Liaghat and Monemizadeh,
  [Prophet Secretary](https://doi.org/10.1137/15M1029394), for the model and 1 − 1/e.
* Chen, Huang, Li and Tang, [Prophet Secretary and Matching: the Significance of the Largest
  Item](https://doi.org/10.1137/1.9781611978322.42), SODA 2025. Section 2.3 describes activation
  and conditional winning probabilities, Lemma 7 gives the typewise criterion, and Appendix B
  gives the subset inequalities and the reduction to a chain.
* Ehsani, Hajiaghayi, Kesselheim and Singla (SODA 2018) and Lee and Singla (ESA 2018)
  for independent arrival times.
* [A sharper upper bound for prophet secretary and a near-exact value for one sure offer](https://doi.org/10.5281/zenodo.25213527),
  Zenodo, 2026, for the sure-offer witness family, the two-state schedules, the constant C_P
  and the conjecture C = C_P.
* A. Cristi and B. Ziliotto, [Prophet inequalities require only a constant number of
  samples](https://doi.org/10.1007/s10107-026-02437-y), Mathematical Programming, 2026, for rare
  added offers combined with a minimax theorem, the pattern behind the credits.
* J. Correa, P. Foncea, R. Hoeksma, T. Oosterwijk and T. Vredeveld,
  [Posted price mechanisms and optimal threshold strategies for random arrivals](https://doi.org/10.1287/moor.2020.1105),
  Mathematics of Operations Research 46 (2021), for the tight i.i.d. guarantee.
* N. Singhal, [The sharp prophet secretary inequality](https://arxiv.org/abs/2612.26657v1),
  for the reported reduction to one constant offer and i.i.d. rivals (Theorem 1.1)
  and the limiting game with a running reward (Corollary 13.1).
* N. Singhal, [The prophet secretary ratio with one deterministic offer and IID random offers](https://arxiv.org/src/2612.26657v1),
  companion in anc/Companion.pdf in the v1 source archive, 16 December 2026.
* S. Banerjee, T. Jiang and K. Munagala,
  [The price of universality in prophet inequalities](https://arxiv.org/abs/2612.18802v1),
  for the excess-gain obstruction under adversarial order and arbitrary nondecreasing
  utility (Theorem 3).
* S. Li, Z. Liang and J. Ye, [Prophet Secretary with One Special Item](https://arxiv.org/abs/2612.24472v1),
  which reports an asymptotic adaptive optimum of about 0.72263538 for one constant and
  i.i.d. rivals (Theorem 2.4 and Appendix A.6),
  and bounds preassigned clock tests in the bounded sparse regime (Theorem C.1).
* Lemmarc, [Improved Bounds for the Prophet Secretary Problem](https://doi.org/10.5281/zenodo.25260926),
  Zenodo, 2026, which claims 0.7221 ≤ C < 0.7226354 with computer assistance, and whose
  Lemmas 2–3 and §§3.1–4 supply the calibration and rank pricing adapted here.
* T. Correia, [A Certified 0.708 Competitive Ratio for the Prophet Secretary Problem via Coupled
  Arrival-Time Clocks](https://doi.org/10.5281/zenodo.25270329), Zenodo, 2026, which claims C ≥ 0.708.
* P. Dütting, M. Feldman and M. Molina, [The prophet secretary problem with one exception](https://github.com/mathieu-molina/Prophet-Secretary---One-exception/tree/6426e36b8e1618cac7c6df7e747330dc4ffbf692),
  a work-in-progress note that claims a random special item is no harder than a sure one and reports 0.7226352 < ρ_D < 0.7226355.
* Y. Shmalo, [A prophet secretary instance with ratio below 0.7230](https://doi.org/10.5281/zenodo.24147150),
  Zenodo, 2026, which reports C < 0.72294.
* Y. Feng, Y. Jin, X. Wu and X. Xiang, [Mean-only Prophet Inequalities](https://arxiv.org/abs/2610.24711v1),
  which report 0.6902 in the mean-only model and an asymptotic worst-case ratio of at most
  0.694451 for deterministic regular precommitted thresholds (Theorem C.8).
* D. Li, [arXiv:2611.40741v2](https://arxiv.org/abs/2611.40741v2), which reports 0.7000149 in the
  mean-only model with a running-maximum rule, and extends the asymptotic regular precommitted
  bound to randomized thresholds (Theorem 6.2), a reported adaptive-versus-precommitted separation.
* N. Arnosti and W. Ma, [Tight guarantees for static threshold policies in the prophet secretary
  problem](https://doi.org/10.1287/opre.2022.2419), Operations Research 71 (2023), for the tight
  guarantee of static thresholds.
* A. Liu, R. Paes Leme, M. Pál, J. Schneider and B. Sivan, [Variable decomposition for prophet
  inequalities and optimal ordering](https://doi.org/10.1145/3465456.3467598), EC 2021, for
  guarantees on small variables, a predecessor of the diffuse comparison.

## Build

Run `bash scripts/check.sh` with the pinned Lean toolchain and Mathlib. It builds the library
with warnings as errors, audits the axioms of every listed declaration, compiles the example
above and checks that the audit covers every declaration cited in the paper
with this library’s `\lean{...}` TeX command.

Licensed under Apache-2.0.

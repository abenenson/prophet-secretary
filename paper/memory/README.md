# How much memory does prophet secretary need?

[Paper II · PDF](prophet-secretary-memory.pdf) · [TeX](prophet-secretary-memory.tex) · [Verification table](verification.tex) · [Library](../../README.md) · [Paper I](../adaptivity/README.md)

After rejecting an offer, an optimal seller can forget its value. The seller still needs to know who might arrive next. For example, an offer worth five can be worth taking once the only buyer willing to pay ten has passed. Two histories at the same position can give different answers to that question.

A **flag** records whether one label chosen before play has arrived. A controller with **$b$ writable bits** can change its state on every rejection, with at most $2^b$ states. Both see the current position, label and offer. The bit bounds below count information carried between arrivals. The decision table and computation within a transition are free.

## Approximating the online optimum

Let $V$ be the best expected online payoff on this instance. The target is $(1-\varepsilon)V$. These results are **unconditional** and concern finite supports. The bit budgets allow no additional flags. The upper bounds supply controllers that ignore arrival dates. The lower bounds allow access to dates. Write $T=\min(n,1/\varepsilon)$ for $\varepsilon \gt 0$ and $T=n$ at zero error.

| Question | Result | Lean declarations in `ProphetSeparation` |
| --- | --- | --- |
| Can one bit lose value? | With six offers, $V=231/256$. Any one-bit controller loses at least $1/960$. | [`Online.Six.online_eq`](../../ProphetSeparation/Online/Game.lean), [`Online.Six.reward_add_gap_le_online`](../../ProphetSeparation/Online/Six.lean) |
| What if all laws coincide? | The position determines the remaining count. Zero bits attain $V$. | [`Online.one_law_bits`](../../ProphetSeparation/Online/TwoRates.lean) |
| What if there are at most $r$ laws? | For fixed $r \ge 2$ and large $T$, the worst-case cost is $\Theta_r(\log_2 T)$. Two laws already give the lower bound. | [`Online.exists_controller_ge_of_lawTypes`](../../ProphetSeparation/Online/Result.lean), [`Online.two_law_regret` and `Online.fixed_law_bits`](../../ProphetSeparation/Online/TwoAverage.lean) |
| Can one budget cover all $n$ and laws? | Yes. For $0 \lt \varepsilon \lt 1$, at most $10^{30}\varepsilon^{-1}(1+\ln(1/\varepsilon))^6$ bits suffice. | [`Online.Direct.exists_controller_ge_of_directBits`](../../ProphetSeparation/Online/Direct/Result.lean), [`Online.Direct.directBits_le`](../../ProphetSeparation/Online/Direct/Budget.lean) |
| How small can such a budget be? | It must grow at least as fast as $\varepsilon^{-\theta}$ for each $0 \lt \theta \lt 1/6$. The paper derives this rate from finite rational instances checked in Lean. | [`PolyMemory.rank_only_relative`](../../ProphetSeparation/PolyMemory/Lower.lean) |

[`PolyMemory.rank_only_relative_seeded`](../../ProphetSeparation/PolyMemory/Seeded.lean) extends the finite lower bound to controllers that use an independent random seed.

### Computing a policy

For explicitly listed rational laws and rational $0 \lt \varepsilon \lt 1$, the deterministic approximation scheme returns a flags-only policy and rational endpoints. The lower endpoint certifies the policy’s reward, the upper endpoint bounds $V$, and the interval has width at most $\varepsilon V$. The policy earns at least $(1-\varepsilon)V$.

Write $k_\varepsilon=\lceil 1/\varepsilon\rceil$ and let $L_{\mathrm{in}}$ be the binary input length, including the accuracy. [`EPTAS.computed_eptas`](../../ProphetSeparation/EPTAS/Compiler.lean) bounds the preprocessing charge plus output length by $f(k_\varepsilon)\cdot (L_{\mathrm{in}}+1)^{84}$. The [factor](../../ProphetSeparation/EPTAS/Bracket.lean) $f(k_\varepsilon)$ is doubly exponential in $1/\varepsilon$, so the result is of structural rather than practical interest.

Lean checks the policy and the value bracket. In the charged word model, the cost of an arithmetic operation depends on the actual bit lengths of its inputs and result. Lean checks these charges and verifies that the bill covers the stated step counts. The traversal step counts are itemized by hand from the loops in [`ProphetSeparation/EPTAS`](../../ProphetSeparation/EPTAS), as explained in [Appendix E.3](appendix/eptas.tex).

The [executable examples](../../scripts/CheckEPTAS.lean) cover zero and positive value.

## Competing with the expected maximum

The prophet sees every offer and takes the largest. Write $P$ for its expected payoff and $C$ for the unrestricted worst-case ratio of $V$ to $P$. For this benchmark the target is $(C-\varepsilon)P$. For each instance, take the supremum of expected payoff divided by $P$ over rules using at most $k$ arrival flags. Its infimum over instances is $D_k$. These ratios allow general laws with a positive finite expected maximum.

| Result | Lean declarations in `ProphetSeparation` |
| --- | --- |
| With zero flags, $D_0 = c_{\mathrm{first}}$. For $k \ge 1$ flags, the worst-case supremum ratio $D_k$ satisfies $D_k \ge C/(1+1/(4k))$. | [`Flags.D_zero`, `Flags.c_adaptive_div_le_D` and `Flags.c_adaptive_div_le_D_refined`](../../ProphetSeparation/Flags/Result.lean) |
| On one instance with 32,768 labels, a single flag attains $V$. Even the supremum for first-eligible rules is below $0.889471 V$. | [`OneFlag.flag_optimal`](../../ProphetSeparation/OneFlag/Flag.lean), [`OneFlag.sup_ratio`](../../ProphetSeparation/OneFlag/Result.lean) |
| For $n \ge 1$ and $T \ge 3$, at most $2T$ flags suffice. With at most $d$ distinct laws, at most $3d\log_2 T$ writable bits suffice. | [`WidthBarrier.upper_rates`](../../ProphetSeparation/WidthBarrier/Rates.lean) |

Splitting the flag budget improves the leading loss to $1/(8k)$. The constant $1/8$ is [optimal for the pooling comparison](../../ProphetSeparation/Flags/Sharp.lean). The loss of an optimal flag policy could have a smaller leading constant.

### Competitive lower bounds

#### A regular extremal running game with a negative depletion slice

In the [running game](../../ProphetSeparation/WidthBarrier/Running.lean), offers arrive in a Poisson stream, one sure offer arrives at a uniform time, and the seller earns a running reward until stopping or expiry. Write $C_{\mathrm{run}}$ for the infimum of the competitive ratio in these games. Paper I’s `c_poisson` omits the running reward.

[Singhal’s unrefereed preprint, arXiv:2612.26657v1](https://arxiv.org/abs/2612.26657v1) proves attainment and normalization in an enlarged class (Proposition 3.3 and Theorem 5.4). Lemma 4.1 gives a common lower slope at finite intensity. Almost sure uniqueness of the maximum in Theorem 5.4 rules out stream atoms above the sure price in the game of Corollary 13.1. Theorem 1.1 gives a strict gap above $C$ at every fixed finite horizon. Attainment here concerns the relaxation.

The core library proves attainment and regularity for $C_{\mathrm{run}}$ directly in Lean 4, independently of Singhal’s finite-approximation input (FA). It constructs a [regular minimizer](../../ProphetSeparation/WidthBarrier/BaseGame.lean) with running rate $d \gt 0$, an atomless intensity measure $\Lambda$ on bounded marks and a common positive lower bound on the slopes of both continuation values, one before the sure offer arrives and one after.

The proof also constructs a **dominated slice with negative depletion**. [`WidthBarrier.sliceLimit_nonempty`](../../ProphetSeparation/WidthBarrier/Existence/Result.lean) gives shrinking slices at the bottom of the mark support. Each is a probability measure $\nu$ with $\lambda_0\nu \le \Lambda$ for some $0 \lt \lambda_0 \le 1$. Their depletion coefficients converge to a positive multiple of an integral that the [kernel-checked sign certificate](../../ProphetSeparation/SignCert.lean) proves negative. Hence some slice has $J_\nu \lt 0$ ([`WidthBarrier.baseGame_nonempty`](../../ProphetSeparation/WidthBarrier/Existence/Result.lean)).

#### What the core proves without (FA)

Let $B(k,S)$ be the worst-case supremum ratio on finite supports with $S \ge 1$ states and $k$ [designated records](../../ProphetSeparation/WidthBarrier/Model.lean). Each record tells whether a chosen buyer has arrived and, if so, the arrival rank, date and offer.

**Comparing the benchmarks ([Theorem 10, §5.2](sections/competitive.tex)).** Restricting the infimum defining $D_k$ to finite supports can only raise it. On those inputs a one-state controller can simulate any flag rule by reading just the presence fields and ignoring dates. Thus $D_k \le B(k,1)$ ([`Flags.D_le_memoryBound`](../../ProphetSeparation/WidthBarrier/First.lean)). Every controller earns at most $V$, and [Paper I](../adaptivity/README.md) shows that finite supports give the same infimum $C$ as general laws. Hence $B(k,S) \le C$ ([`WidthBarrier.memoryBound_le_c_adaptive`](../../ProphetSeparation/WidthBarrier/First.lean)).

Combining the flag guarantee of Theorem 2 with Theorem 10 gives, for some $c_0 \gt 0$ and every $k \ge 1$,

$$
\frac{C}{1+1/(4k)} \le D_k \le B(k,1) \le C_{\mathrm{run}}-\frac{c_0}{1+k}.
$$

[`Flags.running_deficit`](../../ProphetSeparation/WidthBarrier/Existence/Result.lean) bounds $C_{\mathrm{run}}-D_k$ below by $c_0/(1+k)$ even for $k=0$. Lean proves $C \le C_{\mathrm{run}}$ by taking the limit as $k$ grows ([`c_adaptive_le_c_running`](../../ProphetSeparation/WidthBarrier/Existence/Result.lean)).

With one state and no records, [`WidthBarrier.memoryBound_zero_one`](../../ProphetSeparation/WidthBarrier/First.lean) and [Paper I](../adaptivity/README.md) already give $B(0,1)=c_{\mathrm{first}} \le C-10^{-11}$ without using the running game.

| Result | Lean declaration in `ProphetSeparation` |
| --- | --- |
| One sure offer and two nonempty i.i.d. populations suffice for a family of hard instances. | [`WidthBarrier.hard_family_running`](../../ProphetSeparation/WidthBarrier/Existence/Result.lean) |
| Every fixed $S \ge 1$ satisfies $B(0,S) \lt C_{\mathrm{run}}$. With one state, $B(k,1) \le C_{\mathrm{run}}-c_0/(1+k)$ for some universal $c_0 \gt 0$. | [`WidthBarrier.memory_deficit_running`](../../ProphetSeparation/WidthBarrier/Existence/Result.lean) |
| For some $b,r \gt 0$, the joint bound is $B(k,S) \le C_{\mathrm{run}}-b/(1+k+S^r)$ for all $k \ge 0$ and $S \ge 1$. | [`WidthBarrier.joint_obstruction_running`](../../ProphetSeparation/WidthBarrier/Existence/Result.lean) |

#### Why the running benchmark is exact under (FA)

**[Theorem 12, Appendix H](appendix/comparison.tex).** The Lean proof of $C_{\mathrm{run}}=C$ for our first-event model is conditional only on Singhal’s finite-approximation input (FA). This is the single argument of [`c_running_eq_c_adaptive_of`](../../comparison/RunningComparison/Result.lean).

**Singhal’s results.** In [Singhal’s notation](https://arxiv.org/abs/2612.26657v1), $c$ is the unrestricted finite infimum and $C$ is the infimum with one constant offer and i.i.d. rivals. We use $C$ for the unrestricted constant and write $C_{\mathrm{anc}}$ for the anchored one. Singhal’s Lean proofs establish the following results.

- The [universal comparison](https://github.com/NavneelSinghal/prophet-inequalities/blob/9672160e9d59da4eb36fb8717f40949e48035e1a/lean/ProphetSecretary/Proofs/Extremal.lean#L89-L97) gives $V\ge cP$ for every game in his enlarged class.
- The [restricted comparison](https://github.com/NavneelSinghal/prophet-inequalities/blob/9672160e9d59da4eb36fb8717f40949e48035e1a/lean/ProphetSecretary/Proofs/Extremal.lean#L76-L83) gives $V\ge C_{\mathrm{anc}}P$ with one sure offer, a finite stream intensity on bounded marks and a running reward.
- [`Sharp.PS.sharp_secretary`](https://github.com/NavneelSinghal/prophet-inequalities/blob/9672160e9d59da4eb36fb8717f40949e48035e1a/lean/ProphetSecretary/Proofs/Assembly.lean#L33-L38) proves $c=C_{\mathrm{anc}}$ and strict nonattainment at every fixed finite horizon. With Singhal’s [companion paper](https://github.com/NavneelSinghal/prophet-inequalities/blob/9672160e9d59da4eb36fb8717f40949e48035e1a/Companion.pdf) and [`Sharp.IID.sharp_ratio`](https://github.com/NavneelSinghal/prophet-inequalities/blob/9672160e9d59da4eb36fb8717f40949e48035e1a/lean/ProphetSecretary/Proofs/Companion.lean#L179-L181), this gives $C=c=C_{\mathrm{anc}}\approx 0.7226353826795860626343151148$ to 28 decimal places.
- [Corollary 13.1](https://arxiv.org/pdf/2612.26657v1#page=123) and [`Sharp.PS.finite_approximations`](https://github.com/NavneelSinghal/prophet-inequalities/blob/9672160e9d59da4eb36fb8717f40949e48035e1a/lean/ProphetSecretary/Proofs/Assembly.lean#L41-L50) give a restricted game attaining $c$ at unit running rate. For every such limiting pair of sure price and intensity, the specified finite ratios tend to $c$.

Together these results already identify the infimum for bounded restricted streams in Singhal’s policy model.

**How the models connect.** We compare the same finite games in two ways. The [finite Bellman recursions and expected maxima agree](../../comparison/RunningComparison/Finite.lean), giving $c \le C$. Singhal’s construction replaces the running reward by a rare prize and divides the stream into independent slots. Each slot pays its largest mark, or zero if empty.

In our first-event model, [`RunningComparison.online_limit`](../../comparison/RunningComparison/Grid.lean) and [`RunningComparison.prophet_limit`](../../comparison/RunningComparison/Prophet.lean) recover the two values separately, even for unbounded marks of finite first moment. For a positive benchmark, [`ratio_limit` and its unit-rate specialization `approximant_limit`](../../comparison/RunningComparison/Limits.lean) give convergence of the ratios. These four results need only [`RunningComparison.FiniteIdentities`](../../comparison/RunningComparison/Input.lean), which specifies the finite recursions, slot laws and analytic identities. It assumes no comparison, limiting pair or infimum property.

For the pair supplied by (FA), Singhal’s theorem gives $c$ as the limit of the very same ratios. Uniqueness of the limit gives $C_{\mathrm{run}} \le c \le C$ ([`c_running_le_c_adaptive_of`](../../comparison/RunningComparison/Assembly.lean)). The proof needs no identification of continuous policy spaces. The negative depletion slice comes from the core’s own minimizer.

#### Memory costs under (FA)

The [consequences of Theorem 12](../../comparison/RunningComparison/Result.lean) take the same input (FA). All names below are in `ProphetSeparation`.

| Consequence at $C$ | Lean declaration |
| --- | --- |
| One sure offer and two nonempty i.i.d. populations give a family of hard instances. | `WidthBarrier.hard_family_at_C_of` |
| Every fixed $S \ge 1$ satisfies $B(0,S) \lt C$. With one state, $B(k,1) \le C-a/(1+k)$ for some universal $a \gt 0$. | `WidthBarrier.memory_deficit_at_C_of` |
| For some $b,r \gt 0$, $B(k,S) \le C-b/(1+k+S^r)$ for all $k \ge 0$ and $S \ge 1$. | `WidthBarrier.joint_obstruction_at_C_of` |
| For some $a \gt 0$ and every $k \ge 1$, $a/(1+k) \le C-D_k \le C/(4k+1)$. Thus $C-D_k=\Theta(1/k)$. | `Flags.adaptive_deficit_at_C_of` |
| For the target $(C-\varepsilon)P$, the budgets match for two populations with a sure offer and for at most $d$ laws with fixed $d \ge 3$. | `WidthBarrier.matching_rates_at_C_of` |

For large $T$, [Theorem 11](sections/competitive.tex) gives $\Theta(T)$ flags without writable state or $\Theta(\log_2 T)$ writable bits without records on these classes. The upper bounds hold without (FA). The matching lower bounds at $C$ use (FA).

## Using the comparison in Lean

The [`running_comparison` package](../../comparison/README.md) depends on `prophet_separation` by the relative path `..`. To use both in a new project, place an empty `consumer/` directory next to a full v2.1.0 checkout named `prophet-secretary/`. Copy `prophet-secretary/lean-toolchain` into `consumer/` and save the following as `consumer/lakefile.toml`. Lake finds the core through `comparison/`, so only one dependency is needed.

```toml
name = "comparison_consumer"

[[require]]
name = "running_comparison"
path = "../prophet-secretary/comparison"

[[lean_lib]]
name = "Consumer"
```

Save the following as `consumer/Consumer.lean` and run `lake build --wfail Consumer` from `consumer/`. The first example takes a finite model as an argument. The second uses (FA) directly to prove the strict gap for $S$ states without records.

```lean
import RunningComparison

open ProphetSeparation

example (M : RunningComparison.FiniteModel) : c_running = c_adaptive :=
  ProphetSeparation.c_running_eq_c_adaptive_of ⟨M⟩

example (h : RunningComparison.UpstreamFiniteApproximation) (S : ℕ) (hS : 0 < S) :
    WidthBarrier.memoryBound 0 S < c_adaptive :=
  (WidthBarrier.memory_deficit_at_C_of h).1 S hS
```

The comparison package places `ProphetSeparation.c_running_eq_c_adaptive_of` in the core namespace because both constants belong to the core. The theorem requires `import RunningComparison`. Qualify `RunningComparison.P`, `RunningComparison.top` and `RunningComparison.step` to avoid name collisions.

### Supplying (FA)

[`Input.lean`](../../comparison/RunningComparison/Input.lean) states (FA) as `RunningComparison.UpstreamFiniteApproximation`, defined as `Nonempty RunningComparison.FiniteModel`. The full model extends `RunningComparison.FiniteIdentities`. The theorem applies to every model satisfying the fields. The table at the top of the file gives the intended assignment to Singhal’s declarations. The fields alone do not uniquely specify that assignment.

To discharge (FA) in a project with Singhal’s proofs available, fill the fields of one `RunningComparison.FiniteModel` with the cited definitions and theorems. The Bellman identities, slot laws, integrability facts and finite bounds must use the same data. With those definitions in place, `Sharp.PS.finite_approximations` supplies the `finite_approximations` field. The resulting model `M` gives the witness `⟨M⟩`.

### Checking the comparison package

Run the following from the repository root.

```sh
cd comparison
lake build --wfail
lake env lean -DwarningAsError=true -DautoImplicit=false Verify.lean
```

[`Verify.lean`](../../comparison/Verify.lean) checks that the proof imports no modules from Singhal’s library and reports the axioms used. The package checks the implication from (FA) and leaves the witness to the caller. Singhal’s library is not a Lake dependency.

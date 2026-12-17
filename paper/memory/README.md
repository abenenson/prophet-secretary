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

Our self-contained Lean 4 proof establishes attainment and regularity for $C_{\mathrm{run}}$ directly, without identifying the two models. It constructs a [regular minimizer](../../ProphetSeparation/WidthBarrier/BaseGame.lean) with running rate $d \gt 0$, an atomless intensity measure $\Lambda$ on bounded marks and a common positive lower bound on the slopes of both continuation values, one before the sure offer arrives and one after.

The proof also constructs a **dominated slice with negative depletion**. [`WidthBarrier.sliceLimit_nonempty`](../../ProphetSeparation/WidthBarrier/Existence/Result.lean) gives shrinking slices at the bottom of the mark support. Each is a probability measure $\nu$ with $\lambda_0\nu \le \Lambda$ for some $0 \lt \lambda_0 \le 1$. Their depletion coefficients converge to a positive multiple of an integral that the [kernel-checked sign certificate](../../ProphetSeparation/SignCert.lean) proves negative. Hence some slice has $J_\nu \lt 0$ ([`WidthBarrier.baseGame_nonempty`](../../ProphetSeparation/WidthBarrier/Existence/Result.lean)).

#### What the running benchmark tells us

Let $B(k,S)$ be the worst-case supremum ratio on finite supports with $S \ge 1$ states and $k$ [designated records](../../ProphetSeparation/WidthBarrier/Model.lean). Each record tells whether a chosen buyer has arrived and, if so, the arrival rank, date and offer.

**Comparing the benchmarks ([Theorem 10, §5.2](sections/competitive.tex)).** Restricting the infimum defining $D_k$ to finite supports can only raise it. On those inputs a one-state controller can simulate any flag rule by reading just the presence fields and ignoring dates. Thus $D_k \le B(k,1)$ ([`Flags.D_le_memoryBound`](../../ProphetSeparation/WidthBarrier/First.lean)). Every controller earns at most $V$, and [Paper I](../adaptivity/README.md) shows that finite supports give the same infimum $C$ as general laws. Hence $B(k,S) \le C$ ([`WidthBarrier.memoryBound_le_c_adaptive`](../../ProphetSeparation/WidthBarrier/First.lean)).

Combining the flag guarantee of Theorem 2 with Theorem 10 gives, for some $c_0 \gt 0$ and every $k \ge 1$,

$$
\frac{C}{1+1/(4k)} \le D_k \le B(k,1) \le C_{\mathrm{run}}-\frac{c_0}{1+k}.
$$

[`Flags.running_deficit`](../../ProphetSeparation/WidthBarrier/Existence/Result.lean) bounds $C_{\mathrm{run}}-D_k$ below by $c_0/(1+k)$ even for $k=0$. Lean proves $C \le C_{\mathrm{run}}$ by taking the limit as $k$ grows ([`c_adaptive_le_c_running`](../../ProphetSeparation/WidthBarrier/Existence/Result.lean)). The comparison hypothesis (H), $C_{\mathrm{run}} \le C$, is therefore equivalent to $C_{\mathrm{run}}=C$.

**The competitive dichotomy.** If $C \lt C_{\mathrm{run}}$, even unrestricted play falls short of $C_{\mathrm{run}}$ by $C_{\mathrm{run}}-C$ in the worst case. The bounds against that benchmark alone then do not separate memory budgets. If $C_{\mathrm{run}}=C$, every fixed number of states without extra records falls strictly short of $C$ and $C-D_k=\Theta(1/k)$ for $k$ designated flags.

| Result | Lean declaration in `ProphetSeparation` |
| --- | --- |
| One sure offer and two nonempty i.i.d. populations suffice for a family of hard instances. | [`WidthBarrier.hard_family_running`](../../ProphetSeparation/WidthBarrier/Existence/Result.lean) |
| Every fixed $S \ge 1$ satisfies $B(0,S) \lt C_{\mathrm{run}}$. With one state, $B(k,1) \le C_{\mathrm{run}}-c_0/(1+k)$ for some universal $c_0 \gt 0$. | [`WidthBarrier.memory_deficit_running`](../../ProphetSeparation/WidthBarrier/Existence/Result.lean) |
| For some $b,r \gt 0$, the joint bound is $B(k,S) \le C_{\mathrm{run}}-b/(1+k+S^r)$ for all $k \ge 0$ and $S \ge 1$. | [`WidthBarrier.joint_obstruction_running`](../../ProphetSeparation/WidthBarrier/Existence/Result.lean) |

Under (H), [`Flags.adaptive_deficit`](../../ProphetSeparation/WidthBarrier/Existence/Result.lean) gives the two-sided bound $c_0/(1+k) \le C-D_k \le C/(4k+1)$ for some $c_0 \gt 0$ and every $k \ge 1$. This gives the stated order as $k$ grows.

#### Transfer to the unrestricted constant

In either case, with one state and no records, [`WidthBarrier.memoryBound_zero_one`](../../ProphetSeparation/WidthBarrier/First.lean) and [Paper I](../adaptivity/README.md) already give $B(0,1)=c_{\mathrm{first}} \le C-10^{-11}$ unconditionally.

[Singhal’s Corollary 13.1](https://arxiv.org/pdf/2612.26657v1#page=123) gives a limiting game with ratio $C$. Deducing (H) from it requires an exact identification of the models, which we do not verify.

Under (H), [`WidthBarrier.memory_deficit_of_comparison` and `WidthBarrier.joint_obstruction_of_comparison`](../../ProphetSeparation/WidthBarrier/Existence/Result.lean) transfer the gaps to $C$. For the target $(C-\varepsilon)P$, Theorem 11 uses [`WidthBarrier.matching_rates_of_comparison`](../../ProphetSeparation/WidthBarrier/Existence/Result.lean) to give matching costs of $\Theta(T)$ flags or $\Theta(\log_2 T)$ writable bits for large $T$. These rates hold both for the two populations with a sure offer and for the class of at most $d$ laws for each fixed $d \ge 3$.

# Prophet secretary, adaptivity and memory

[![Lean CI](https://github.com/abenenson/prophet-secretary/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/abenenson/prophet-secretary/actions/workflows/lean.yml) [![Release](https://img.shields.io/github/v/release/abenenson/prophet-secretary)](https://github.com/abenenson/prophet-secretary/releases/latest)

A seller knows the distributions of $n$ independent offers, sees them in random order and may accept one. What does the seller gain by remembering who has already arrived, and how much memory is enough?

| Paper | Read | Explore the proofs |
| --- | --- | --- |
| I · The prophet secretary constant exceeds every non-adaptive guarantee | [PDF](paper/adaptivity/prophet-secretary-adaptivity.pdf) · [DOI](https://doi.org/10.5281/zenodo.25337542) | [Adaptivity guide](paper/adaptivity/README.md) |
| II · How much memory does prophet secretary need? | [PDF](paper/memory/prophet-secretary-memory.pdf) | [Memory guide](paper/memory/README.md) |

**I · Adaptivity.** A first-eligible rule accepts the first offer that passes a test fixed in advance for its position, identity and value. Against the expected maximum, remembering the past strictly improves the best worst-case guarantee. The best first-eligible ratio, even with mixtures, satisfies $c_{\mathrm{first}} + 10^{-11} \le C$ for the unrestricted constant $C$ ([`c_first_add_le_c_adaptive`](ProphetSeparation/WindowStrong/Result.lean)).

**II · Memory.** On finite supports with $0 \lt \varepsilon \lt 1$, $\widetilde O(1/\varepsilon)$ writable bits suffice to earn $(1-\varepsilon)$ times the **best online value on the same instance** $V$, independently of $n$ and the laws ([`Online.Direct.exists_controller_ge_of_directBits`](ProphetSeparation/Online/Direct/Result.lean)). Any uniform budget requires $\Omega_\theta(\varepsilon^{-\theta})$ bits for each $0 \lt \theta \lt 1/6$, even with unlimited preprocessing, read-only tables, visible dates and randomization. The paper derives this rate from [`PolyMemory.rank_only_relative`](ProphetSeparation/PolyMemory/Lower.lean) and [`PolyMemory.rank_only_relative_seeded`](ProphetSeparation/PolyMemory/Seeded.lean). For at most $r$ laws with fixed $r \ge 2$, the cost is $\Theta_r(\log_2 T)$ for large $T=\min(n,1/\varepsilon)$ ([`Online.fixed_law_bits`](ProphetSeparation/Online/TwoAverage.lean)).

For listed rational laws, a deterministic EPTAS computes a flags-only policy and brackets $V$ within $\varepsilon V$. Lean checks the policy, the value bracket and the arithmetic charges in the charged word model, where operation costs use actual bit lengths ([`EPTAS.computed_eptas`](ProphetSeparation/EPTAS/Compiler.lean)). The traversal step counts are itemized by hand from the loops in [`ProphetSeparation/EPTAS`](ProphetSeparation/EPTAS), as explained in [Appendix E.3](paper/memory/appendix/eptas.tex). With those counts, the preprocessing charge plus output length is at most $f(k_\varepsilon)\cdot(L_{\mathrm{in}}+1)^{84}$ for $k_\varepsilon=\lceil1/\varepsilon\rceil$ and binary input length $L_{\mathrm{in}}$. The factor $f(k_\varepsilon)$ is doubly exponential in $1/\varepsilon$, so the result is of structural rather than practical interest.

Let $C$ be the worst-case ratio of $V$ to the expected maximum. For $k \ge 1$ preselected arrival flags, the worst-case supremum ratio $D_k$ satisfies $D_k \ge C/(1+1/(4k))$ ([`Flags.c_adaptive_div_le_D`](ProphetSeparation/Flags/Result.lean)). The refined constant $1/8$ is optimal for the [pooling comparison](ProphetSeparation/Flags/Sharp.lean).

[Singhal’s preprint](https://arxiv.org/abs/2612.26657v1) proves attainment in a related relaxation and gives bounds on slopes and restrictions on atoms. Our self-contained Lean 4 proof works directly in our model. It constructs a regular minimizer for the running-reward infimum $C_{\mathrm{run}}$ and a **dominated slice with negative depletion** ([`WidthBarrier.baseGame_nonempty`](ProphetSeparation/WidthBarrier/Existence/Result.lean)).

**The [competitive dichotomy](paper/memory/README.md#competitive-lower-bounds).** [Theorem 10](paper/memory/sections/competitive.tex) combines the flag guarantee with [`WidthBarrier.memory_deficit_running`](ProphetSeparation/WidthBarrier/Existence/Result.lean). Lean proves $C \le C_{\mathrm{run}}$ ([`c_adaptive_le_c_running`](ProphetSeparation/WidthBarrier/Existence/Result.lean)). The comparison hypothesis (H), $C_{\mathrm{run}} \le C$, is therefore equivalent to $C_{\mathrm{run}}=C$.

If $C \lt C_{\mathrm{run}}$, even unrestricted play falls short of the running benchmark in the worst case. If $C_{\mathrm{run}}=C$, every fixed number of states without extra records falls strictly short of $C$ and $C-D_k=\Theta(1/k)$ for $k$ designated flags. In either case, one state without records gives $c_{\mathrm{first}}$, so Paper I already gives a strict gap below $C$.

## Use in Lean

Both papers use the Lake package `prophet_separation` and the namespace `ProphetSeparation`.
Match the [Lean toolchain](lean-toolchain) and [Mathlib revision](lake-manifest.json), then add this dependency to `lakefile.toml`.

```toml
[[require]]
name = "prophet_separation"
git = "https://github.com/abenenson/prophet-secretary"
rev = "v2.0.0"
```

The example connects zero flags to Paper I and extracts the logarithmic lower bound for two laws. Here `Online.sufficient n 2 ε d` means that for every finite-support instance $I$ with $n$ offers and at most two distinct laws, a controller with no designated flags and at most $d$ writable bits earns at least $(1-\varepsilon)V(I)$ in expectation, where $V(I)$ is the online optimum on that instance.

```lean
module
import ProphetSeparation

open ProphetSeparation ProphetSeparation.WidthBarrier

example : Flags.D 0 = c_first := Flags.D_zero

example : c_first + 1 / 10^11 ≤ c_adaptive := c_first_add_le_c_adaptive

open Real in
example : ∃ a T₀ : ℝ, 0 < a ∧ ∀ n : ℕ, ∀ ε : ℝ, 0 ≤ ε → T₀ ≤ budgetScale n ε →
    ∀ d : ℕ, Online.sufficient n 2 ε d → a * logb 2 (budgetScale n ε) ≤ d := by
  obtain ⟨a, _, T₀, ha, _, _, h⟩ := Online.fixed_law_bits (r := 2) le_rfl
  exact ⟨a, T₀, ha, fun n ε he hT ↦ (h n ε he hT).1⟩

#check EPTAS.computed_eptas
```

## Verify

Run `bash scripts/check.sh` from the repository root. [Lean CI](.github/workflows/lean.yml) runs the same command. It builds with warnings as errors, compiles the example above, tests the approximation scheme and checks each paper’s verification table and Lean citations separately.

[Verify.lean](Verify.lean) lists the declarations by paper and topic. The audit permits only `propext`, `Classical.choice` and `Quot.sound`. The [depletion certificate check](scripts/CheckSignCert.lean) must use no axioms.

## Where to start

[ProphetSeparation.lean](ProphetSeparation.lean) imports both papers. Import `ProphetSeparation.Model` alone for the finite game.

| Topic | Modules under `ProphetSeparation` |
| --- | --- |
| Game and benchmarks | [Model](ProphetSeparation/Model.lean), [Bellman](ProphetSeparation/Bellman.lean), [General](ProphetSeparation/General.lean), [Embedding](ProphetSeparation/Embedding.lean), [Dyadic](ProphetSeparation/Dyadic.lean) |
| I · First-eligible rules and bounds | [First](ProphetSeparation/First.lean), [Date](ProphetSeparation/Date), [Calibration](ProphetSeparation/Calibration), [Upper](ProphetSeparation/Upper), [Barrier](ProphetSeparation/Barrier), [Conflict](ProphetSeparation/Conflict), [Sharp](ProphetSeparation/Sharp) |
| I · Separation | [Window](ProphetSeparation/Window), [Waiting](ProphetSeparation/Waiting), [WindowStrong](ProphetSeparation/WindowStrong), [Guarantees](ProphetSeparation/Guarantees.lean) |
| II · Online value and approximation | [Online](ProphetSeparation/Online), [Online.Direct](ProphetSeparation/Online/Direct), [PolyMemory](ProphetSeparation/PolyMemory), [EPTAS](ProphetSeparation/EPTAS) |
| II · Competition with the prophet | [Flags](ProphetSeparation/Flags), [OneFlag](ProphetSeparation/OneFlag), [WidthBarrier](ProphetSeparation/WidthBarrier), [WidthBarrier.Existence](ProphetSeparation/WidthBarrier/Existence), [SignCert](ProphetSeparation/SignCert.lean) |

## Citation and licence

Please cite the paper you use and the corresponding software version. See [CITATION.cff](CITATION.cff) for metadata and [Zenodo](https://doi.org/10.5281/zenodo.25337453) for the archived v1.0.0 software. The library uses the [Apache License 2.0](LICENSE).

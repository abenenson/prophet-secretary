# Comparing the running and adaptive prophet secretary constants

This package proves `ProphetSeparation.c_running_eq_c_adaptive_of` under one explicit
hypothesis, `RunningComparison.UpstreamFiniteApproximation`. Both constants are the
definitions from the parent library. The comparison and the resulting memory bounds
are **conditional**. This package neither imports the external proof archive nor
constructs a witness for the hypothesis.

The four limits have a smaller hypothesis. They hold for **every** model satisfying
`RunningComparison.FiniteIdentities`. This record specifies the finite values,
slot laws, recurrences and elementary analytic facts. It requires no comparison,
limiting pair or infimum property. `online_limit` and `prophet_limit` apply to every
running game. `ratio_limit` requires a positive benchmark, and `approximant_limit`
also assumes unit drift.

## What the input says

[Input.lean](RunningComparison/Input.lean) gives a field-by-field correspondence to
[Singhal's Lean archive](https://github.com/NavneelSinghal/prophet-inequalities/tree/9672160e9d59da4eb36fb8717f40949e48035e1a).
The full hypothesis asks for one `FiniteModel` extending `FiniteIdentities` with
the remaining data and statements. In particular, its `finite_approximations` field asserts existence of a
limiting pair and convergence of the finite ratios for **every** such pair. The same
online values, Poisson maximum laws and finite constant occur throughout the model.

[Singhal's paper](https://arxiv.org/abs/2612.26657v1) gives the universal comparison,
the restricted comparison, equality of the unrestricted and anchored finite constants,
and a limiting pair with finite approximations in Corollary 13.1. These results
already identify the infimum for bounded restricted streams in his policy model.
His lowercase `c` denotes the unrestricted finite constant. His `d` denotes the sure
offer in the limiting pair, whose running reward rate is one.

The comparison holds for **every** inhabitant of `FiniteModel`. The table documents
the intended correspondence and imposes no constraints. In particular, the fields
do not uniquely determine `psAt` or the two restricted-game projections. Only an
explicit assignment of the data and proofs to Singhal's own declarations establishes
the correspondence for a particular witness.

## How the comparison works

1. [Finite](RunningComparison/Finite.lean) identifies the Bellman recursions and
   prophet expectations. It bounds the model's unrestricted constant by
   `ProphetSeparation.c_adaptive`.
2. [Slots](RunningComparison/Slots.lean) uses a rare prize and independent Poisson
   maxima. [Gain](RunningComparison/Gain.lean) and [Grid](RunningComparison/Grid.lean)
   compare the Bellman steps with the parent library's first-event equations.
   [Prophet](RunningComparison/Prophet.lean) computes the benchmark limit. Both
   value limits allow zero drift and unbounded positive marks of finite first moment.
3. [Limits](RunningComparison/Limits.lean) passes to ratios for a positive benchmark.
   [Witness](RunningComparison/Witness.lean) realizes the limiting pair as a running game.
   [Assembly](RunningComparison/Assembly.lean) uses uniqueness of the ratio limit and
   the infimum property to prove `ProphetSeparation.c_running_le_c_adaptive_of`.
4. [Result](RunningComparison/Result.lean) combines this comparison with the converse
   in the parent library. The memory bounds use the parent's independent construction
   of a negative depletion slice. The argument requires no finite attaining instance.

## Build and check

Use Lean 4.36.0. The sole direct Lake dependency is the parent project by relative
path. Run the following from this directory.

```sh
lake build --wfail
lake env lean -DwarningAsError=true -DautoImplicit=false Verify.lean
```

Import `RunningComparison` to use the results. Qualify names such as
`RunningComparison.P`, `RunningComparison.top` and `RunningComparison.step`.
[Verify.lean](Verify.lean) rejects
imports from the external proof package and prints the axiom dependencies. The
permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. A clean axiom
report checks the implication. The finite-model hypothesis remains a premise.

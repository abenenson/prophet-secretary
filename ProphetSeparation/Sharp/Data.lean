module

public import ProphetSeparation.Upper.Income
public import ProphetSeparation.Date.Bonus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A second finite witness for the date problem

One sure price, one individually named random offer, and a hundred million
independent copies of one law. All rewards are in units of 1.218. Thus
the sure price is 1000/1218, the named high price is 1459/1218 and
the jackpot equals the square of the ordinary population.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Sharp

open Upper Finset

/-- Scale common to prices, dates and cubic controls. -/
def S : ℕ := 121800000000000

/-- Number of ordinary labels. -/
def N : ℕ := 100000000

/-- Sure price in grid units. -/
def A : ℕ := 100000000000000

/-- Ordinary intensity and a search tree over ordinary prices. -/
def grid : Grid where
  S := S
  base := A
  num := 1
  den := 40
  tree :=
    (.branch 164000000000000 6 1014100000000000
      (.branch 158300000000000 3 480600000000000
        (.branch 154700000000000 2 311200000000000
          (.leaf 153000000000000)
          (.branch 156500000000000 1 156500000000000
            (.leaf 154700000000000)
            (.leaf 156500000000000)))
        (.branch 160200000000000 2 322300000000000
          (.leaf 158300000000000)
          (.branch 162100000000000 1 162100000000000
            (.leaf 160200000000000)
            (.leaf 162100000000000))))
      (.branch 170000000000000 3 516300000000000
        (.branch 165900000000000 2 333800000000000
          (.leaf 164000000000000)
          (.branch 167900000000000 1 167900000000000
            (.leaf 165900000000000)
            (.leaf 167900000000000)))
        (.branch 172100000000000 2 346300000000000
          (.leaf 170000000000000)
          (.branch 174200000000000 1 174200000000000
            (.leaf 172100000000000)
            (.leaf 174200000000000)))))

theorem valid : grid.good = true := by decide +kernel

/-- The homogeneous part of the game. -/
def D := grid.profile valid

/-- Price in grid units and probability in ten-billionths. -/
def marks : List (ℕ × ℕ) := [(145900000000000, 1290000000)]

/-- Expectation restricted to the positive marks. -/
def weigh (f : ℝ → ℝ) : List (ℕ × ℕ) → ℝ
  | [] => 0
  | (v,p) :: vs => unit 10000000000 p * f (unit S v) + weigh f vs

private theorem sum_marks (f : ℝ → ℝ) (L : List (ℕ × ℕ)) (U : Finset ℝ)
    (h : ∀ z ∈ L, unit S z.1 ∈ U) :
    ∑ v ∈ U, weigh (fun u ↦ if u = v then 1 else 0) L * f v = weigh f L := by
  induction L with
  | nil => simp [weigh]
  | cons z L ih =>
    rcases z with ⟨v,p⟩
    have hv : unit S v ∈ U := h _ List.mem_cons_self
    simp only [weigh, add_mul, sum_add_distrib, ih (fun z hz ↦ h z (List.mem_cons_of_mem _ hz)),
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, ite_eq_left hv]

/-- Support of the named random offer. -/
def supp : Finset ℝ := insert 0 (marks.map (fun z ↦ unit S z.1)).toFinset

/-- Named probability mass function. -/
def namedWeight (v : ℝ) :=
  (if 0 = v then 8710000000 / 10000000000 else 0) +
  weigh (fun u ↦ if u = v then 1 else 0) marks

private theorem weighted (f : ℝ → ℝ) :
    ∑ v ∈ supp, namedWeight v * f v =
    8710000000 / 10000000000 * f 0 + weigh f marks := by
  have h : ∀ z ∈ marks, unit S z.1 ∈ supp :=
    fun z hz ↦ mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩))
  simp only [namedWeight, add_mul, sum_add_distrib, sum_marks _ _ _ h,
    ite_mul, zero_mul, sum_ite_eq, ite_eq_left (show 0 ∈ supp from mem_insert_self _ _)]

theorem weigh_nn {f : ℝ → ℝ} (h : ∀ v, 0 ≤ f v) (L : List (ℕ × ℕ)) :
    0 ≤ weigh f L := by
  induction L with
  | nil => exact le_rfl
  | cons z L ih =>
    rcases z with ⟨v,p⟩
    exact add_nonneg (mul_nonneg (by unfold unit; positivity) (h _)) ih

/-- The named random offer, with mass 0.8710000000 at zero. -/
def named : Law where
  support := supp
  mass := namedWeight
  value_nonneg := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact le_rfl
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    unfold unit
    positivity
  mass_nonneg := by
    intro v _
    unfold namedWeight
    refine add_nonneg ?_ (weigh_nn ?_ _)
    · split <;> norm_num
    · intro u; split <;> norm_num
  total := by
    simpa only [mul_one] using (weighted (fun _ ↦ 1)).trans
      (show _ = (1 : ℝ) by norm_num [marks, weigh, unit])

theorem mean_named (f : ℝ → ℝ) (hf : f 0 = 0) :
    named.mean f = weigh f marks := by
  simpa only [named, Law.mean, hf, mul_zero, zero_add] using weighted f

/-- Jackpot value. -/
def K : ℝ := 10000000000000000

theorem hn : 0 < N := by decide
theorem hk : 2 ≤ K := by norm_num [K]

/-- An ordinary label, including the jackpot. -/
def ordinary : Law := D.competitor hn hk

/-- The complete two-named-label instance, with the random label first. -/
def twoNamed : Instance (N + 1 + 1) := Date.plus (D.witness hn hk) named

theorem sure_price : D.a = 1000 / 1218 := by
  change unit S A = _
  norm_num [unit, S, A]

theorem rate : D.p = 1 / 40 := by
  change unit 40 1 = _
  norm_num [unit]

theorem count : D.vs.length = 12 := by
  change (grid.tree.prices.map (unit S)).length = _
  rw [List.length_map]
  decide +kernel

end ProphetSeparation.Sharp

module

public import ProphetSeparation.Upper.Comparison
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A rank stream for the finite price ladder

The jackpot occupies an interval of length `1 / K`, followed by the prices
in decreasing order. The integral comparison uses this positive rate directly.
Both models share `gain`, the same upper functions, and the same lower bound on
the prophet. `Envelope.ceilings` transfers one numerical certificate to both.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Upper

open MeasureTheory Real Set

/-- Total rate of the stream, including the jackpot. -/
def width (K p : ℝ) (vs : List ℝ) : ℝ := 1 / K + vs.length * p

/-- Reading the price list from the right gives decreasing payments in rank order. -/
def price (K p : ℝ) : List ℝ → ℝ → ℝ
  | [], _ => K
  | v :: vs, z => if z ≤ width K p vs then price K p vs z else v

variable {K p b : ℝ} {vs : List ℝ}

theorem width_nonneg (hK : 2 ≤ K) (hp : 0 ≤ p) (vs : List ℝ) : 0 ≤ width K p vs := by
  have hk : 0 < K := by linarith
  unfold width
  positivity

theorem width_cons (v : ℝ) : width K p (v :: vs) = width K p vs + p := by
  simp only [width, List.length_cons, Nat.cast_add, Nat.cast_one]
  ring

theorem price_bounds (hK : 2 ≤ K) (p : ℝ) (ho : Ordered (3 / 2) b vs) :
    (∀ z, b ≤ price K p vs z) ∧ Antitone (price K p vs) := by
  induction vs generalizing b with
  | nil =>
    change b ≤ 3 / 2 at ho
    exact ⟨fun _ ↦ show b ≤ K by linarith, fun _ _ _ ↦ le_rfl⟩
  | cons v vs ih =>
    obtain ⟨hb, ho⟩ := ho
    obtain ⟨hl, hm⟩ := ih ho
    constructor
    · intro z
      rw [price]
      split
      · exact hb.trans (hl z)
      · exact hb
    · intro x y hxy
      rw [price, price]
      by_cases h : y ≤ width K p vs
      · rw [ite_eq_left h, ite_eq_left (hxy.trans h)]
        exact hm hxy
      · rw [ite_eq_right h]
        split
        · exact hl x
        · exact le_rfl

private theorem split_rank {v : ℝ} (hK : 2 ≤ K) (hp : 0 ≤ p)
    (ho : Ordered (3 / 2) b (v :: vs)) {F g : ℝ → ℝ} (hF : Monotone F) (hg : Continuous g) :
    (∫ z in (0 : ℝ)..width K p (v :: vs), F (price K p (v :: vs) z) * g z) =
    (∫ z in (0 : ℝ)..width K p vs, F (price K p vs z) * g z) +
      F v * ∫ z in width K p vs..width K p (v :: vs), g z := by
  have h : Antitone fun z ↦ F (price K p (v :: vs) z) :=
    hF.comp_antitone (price_bounds hK p ho).2
  have hi (x y : ℝ) : IntervalIntegrable (fun z ↦ F (price K p (v :: vs) z) * g z)
      volume x y := h.intervalIntegrable.mul_continuousOn hg.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (width K p vs)) (hi _ _),
    ← intervalIntegral.integral_const_mul]
  congr 1
  · apply intervalIntegral.integral_congr_Ioo_of_le (width_nonneg hK hp vs)
    intro z hz
    simp [price, hz.2.le]
  · apply intervalIntegral.integral_congr_Ioo_of_le
      (by rw [width_cons]; exact le_add_of_nonneg_right hp)
    intro z hz
    simp [price, not_le.mpr hz.1]

private theorem rank_total (hK : 2 ≤ K) (hp : 0 ≤ p)
    (ho : Ordered (3 / 2) b vs) {F : ℝ → ℝ} (hF : Monotone F) :
    (∫ z in (0 : ℝ)..width K p vs, F (price K p vs z)) =
      1 / K * F K + p * total F vs := by
  induction vs generalizing b with
  | nil => simp [price, width, total]
  | cons v vs ih =>
    have e := split_rank hK hp ho hF (continuous_const (y := (1 : ℝ)))
    simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at e
    rw [e, ih ho.2, total, width_cons]
    ring

private theorem int_exp (s t : ℝ) :
    (∫ z in s..t, exp (-z)) = exp (-s) - exp (-t) := by
  rw [intervalIntegral.integral_comp_neg exp, integral_exp]

private theorem rank_income (hK : 2 ≤ K) (hp : 0 ≤ p)
    (ho : Ordered (3 / 2) b vs) :
    income p b vs + (K - 3 / 2) / (K + 1) ≤
      ∫ z in (0 : ℝ)..width K p vs, (price K p vs z - b) * exp (-z) := by
  have hk : 0 < K := by linarith
  induction vs generalizing b with
  | nil =>
    change b ≤ 3 / 2 at ho
    simp only [income, zero_add, price, width, List.length_nil, Nat.cast_zero, zero_mul,
      add_zero, intervalIntegral.integral_const_mul, int_exp, neg_zero, exp_zero]
    have he : exp (-(1 / K)) ≤ K / (K + 1) := by
      rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), div_mul_eq_mul_div,
        le_div_iff₀ (by positivity)]
      have e := mul_le_mul_of_nonneg_right (add_one_le_exp (1 / K)) hk.le
      rw [add_mul, div_mul_cancel₀ _ hk.ne', one_mul] at e
      linarith
    calc
      _ ≤ (K - b) / (K + 1) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = (K - b) * (1 - K / (K + 1)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  | cons v vs ih =>
    have hb := ho.1
    have hm : Monotone (fun x ↦ x - b) := fun _ _ h ↦ sub_le_sub_right h _
    have hg : Continuous (fun z : ℝ ↦ exp (-z)) := continuous_id'.neg.rexp
    rw [split_rank hK hp ho hm hg, int_exp, income]
    have he : exp (-width K p (v :: vs)) ≤ exp (-((vs.length + 1 : ℕ) * p)) := by
      apply exp_le_exp.mpr
      simp only [width, List.length_cons]
      linarith [one_div_pos.mpr hk]
    have e :
        (∫ z in (0 : ℝ)..width K p vs, (price K p vs z - b) * exp (-z)) =
        (∫ z in (0 : ℝ)..width K p vs, (price K p vs z - v) * exp (-z)) +
        (v - b) * (1 - exp (-width K p vs)) := by
      have h : Antitone (fun z ↦ price K p vs z - v) :=
        fun _ _ h ↦ sub_le_sub_right ((price_bounds hK p ho.2).2 h) _
      have hc : Continuous (fun z : ℝ ↦ exp (-z)) := continuous_id'.neg.rexp
      have ei := int_exp 0 (width K p vs)
      rw [neg_zero, exp_zero] at ei
      rw [← ei, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (h.intervalIntegrable.mul_continuousOn hc.continuousOn)
          (hc.intervalIntegrable _ _ |>.const_mul _)]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [e]
    linarith only [ih ho.2, mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hb)]

namespace Profile

variable (D : Profile) (hK : 2 ≤ K)

/-- A genuine positive-rate jackpot ahead of the rank blocks. -/
def stream : RankStream where
  a := D.a
  P := width K D.p D.vs
  b := fun z ↦ price K D.p D.vs z - D.a
  price_nonneg := D.base
  rate_nonneg := width_nonneg hK D.rate D.vs
  premium_nonneg := fun z _ ↦ sub_nonneg.mpr ((price_bounds hK D.p D.ordered).1 z)
  sorted := fun _ _ _ _ h ↦ sub_le_sub_right ((price_bounds hK D.p D.ordered).2 h) _
  finite := by
    have h : Antitone (fun z ↦ price K D.p D.vs z - D.a) :=
      fun _ _ h ↦ sub_le_sub_right ((price_bounds hK D.p D.ordered).2 h) _
    exact h.intervalIntegrable

/-- A common lower bound on both benchmarks. -/
def lower (K : ℝ) : ℝ := D.a + income D.p D.a D.vs + (K - 3 / 2) / (K + 1)

theorem lower_le_benchmark : D.lower K ≤ (D.stream hK).benchmark := by
  rw [lower, add_assoc]
  exact add_le_add le_rfl (rank_income hK D.rate D.ordered)

theorem response_bound {w y : ℝ} (hw : 0 ≤ w) (hy : 0 ≤ y) :
    (D.stream hK).response w y ≤ (D.stream hK).P * y + gain D.p D.vs w y := by
  let F : ℝ → ℝ := fun v ↦ max (w * v - y) 0
  have hf : Monotone F := fun _ _ h ↦
    max_le_max (sub_le_sub_right (mul_le_mul_of_nonneg_left h hw) _) le_rfl
  have e :
      (D.stream hK).response w y - (D.stream hK).P * y =
        ∫ z in (0 : ℝ)..width K D.p D.vs, F (price K D.p D.vs z) := by
    have h := intervalIntegral.integral_sub ((D.stream hK).response_integrable w y)
      (intervalIntegrable_const (c := y))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    rw [RankStream.response, ← h]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    simp only [stream, F, add_sub_cancel, ← max_sub_sub_right, sub_self]
  rw [rank_total hK D.rate D.ordered hf] at e
  have hk : 0 < K := by linarith
  have hj : 1 / K * F K ≤ w := by
    rw [one_div, inv_mul_le_iff₀ hk, mul_comm K]
    exact max_le (sub_le_self _ hy) (mul_nonneg hw hk.le)
  exact (sub_le_iff_le_add'.mp (e.le.trans (add_le_add hj le_rfl)))

end Profile

namespace Envelope

variable {D : Profile} (E : Envelope D) (hK : 2 ≤ K)

/-- Comparison with every truncated Bellman recursion for the rank stream. -/
theorem poisson_le : (D.stream hK).online ≤ E.Y 1 := by
  apply RankStream.online_le
  intro k
  refine ((D.stream hK).truncation_le E.ca E.cy E.nonnegA E.nonnegY E.da E.dy
    ?_ ?_ k 1 (right_mem_Icc.mpr zero_le_one)).2
  · intro t ht
    exact (D.response_bound hK zero_le_one (E.nonnegA t (Ioo_subset_Icc_self ht))).trans
      (add_le_add le_rfl (E.ga t ht))
  · intro t ht
    have h := D.response_bound hK ht.1.le (E.nonnegY t (Ioo_subset_Icc_self ht))
    change (D.stream hK).response t (E.Y t) + max D.a (E.A t) ≤ _
    linarith only [h, E.gy t ht]

include hK in
/-- A single numerical inequality yields the two upper bounds. The same jackpot
size works in both models. -/
theorem ceilings {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 ≤ c)
    (hl : 0 < D.lower K) (h : E.Y 1 + (1 / N) * E.cost 1 < c * D.lower K) :
    c_finite < c ∧ c_poisson ≤ c := by
  have hf : D.lower K ≤ prophet (D.witness hN hK) := D.witness_prophet hN hK
  have hp := D.lower_le_benchmark hK
  have hn := hl.trans_le hf
  have hn' := hl.trans_le hp
  constructor
  · refine (c_finite_le _ (Nat.succ_pos N) hn).trans_lt ((div_lt_iff₀ hn).mpr ?_)
    exact (E.finite_le hN hK).trans_lt
      (h.trans_le (mul_le_mul_of_nonneg_left hf hc))
  · refine (c_poisson_le _ hn').trans ((div_le_iff₀ hn').mpr ?_)
    have hy : E.Y 1 ≤ E.Y 1 + (1 / N) * E.cost 1 :=
      le_add_of_nonneg_right (mul_nonneg (by positivity)
        (E.cost_nonneg (right_mem_Icc.mpr zero_le_one)))
    exact (E.poisson_le hK).trans
      (hy.trans (h.le.trans (mul_le_mul_of_nonneg_left hp hc)))

end Envelope

end ProphetSeparation.Upper

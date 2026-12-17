module

public import ProphetSeparation.Embedding
public import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truncation and dyadic rounding from below
-/

@[expose] public noncomputable section

namespace ProphetSeparation
namespace General
open Finset MeasureTheory Filter

open scoped Topology

/-- Truncate to `j` and round down in units of `2 ^ (-j)`. -/
def cut (j : ℕ) (x : ℝ) : ℝ :=
  (min ⌊x * 2 ^ j⌋₊ (j * 2 ^ j) : ℕ) / (2 : ℝ) ^ j

theorem cut_measurable (j : ℕ) : Measurable (cut j) := by
  have hm : Measurable (fun i : ℕ ↦ (i : ℝ) / 2 ^ j) := measurable_of_countable _
  exact hm.comp ((measurable_id.mul_const ((2 : ℝ) ^ j)).nat_floor.min
    (measurable_const (a := j * 2 ^ j)))

theorem cut_nonneg (j : ℕ) (x : ℝ) : 0 ≤ cut j x := by
  unfold cut
  positivity

theorem cut_le (j : ℕ) {x : ℝ} (hx : 0 ≤ x) : cut j x ≤ x := by
  have hh : 0 ≤ x * 2 ^ j := by positivity
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ j)).mpr
  exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hh)

theorem cut_mono {x : ℝ} (hx : 0 ≤ x) : Monotone (fun j ↦ cut j x) := by
  apply monotone_nat_of_le_succ
  intro j
  let a := min ⌊x * 2 ^ j⌋₊ (j * 2 ^ j)
  have h1 : a * 2 ≤ ⌊x * 2 ^ (j + 1)⌋₊ := by
    apply Nat.le_floor
    have he : (a : ℝ) ≤ x * 2 ^ j := (Nat.cast_le.mpr (min_le_left _ _)).trans
      (Nat.floor_le (by positivity))
    rw [pow_succ, ← mul_assoc, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right he zero_le_two
  have h2 : a * 2 ≤ (j + 1) * 2 ^ (j + 1) := by
    rw [pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul_right 2 ((min_le_right _ _).trans (Nat.mul_le_mul_right _ (by omega)))
  have he := (Nat.cast_le (α := ℝ)).mpr (le_min h1 h2)
  rw [Nat.cast_mul, Nat.cast_ofNat] at he
  unfold cut
  conv_rhs =>
    arg 2
    rw [pow_succ]
  rw [← div_div]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right he (by positivity)

theorem cut_tendsto {x : ℝ} (hx : 0 ≤ x) : Tendsto (fun j ↦ cut j x) atTop (𝓝 x) := by
  have ht : Tendsto (fun j : ℕ ↦ ((2 : ℝ) ^ j)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hl : Tendsto (fun j : ℕ ↦ x - ((2 : ℝ) ^ j)⁻¹) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds (x := x) |>.sub ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall fun j ↦ cut_le j hx)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with j hj
  have h : ⌊x * 2 ^ j⌋₊ ≤ j * 2 ^ j := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right hj (by positivity))
  rw [cut, min_eq_left h]
  field_simp
  linarith only [Nat.lt_floor_add_one (x * 2 ^ j)]

variable {n : ℕ}

theorem best_continuous : Continuous (best (n := n)) := by
  unfold best
  by_cases h : (univ : Finset (Fin n)).Nonempty
  · simp only [dite_eq_left h]
    exact Continuous.finset_sup'_apply (f := fun i (x : Fin n → ℝ) ↦ x i) h
      (fun i _ ↦ continuous_apply i)
  simp [h]
  exact continuous_const

def truncate (j : ℕ) (x : Fin n → ℝ) : Fin n → ℝ := fun i ↦ cut j (x i)

theorem truncate_measurable (j : ℕ) : Measurable (truncate (n := n) j) := by
  exact Measurable.of_eval fun i ↦ (cut_measurable j).comp (measurable_pi_apply i)

theorem best_mono {x y : Fin n → ℝ} (h : x ≤ y) : best x ≤ best y := by
  by_cases hne : (univ : Finset (Fin n)).Nonempty
  · rw [best, dite_eq_left hne]
    exact sup'_le _ _ fun i _ ↦ (h i).trans (le_best y i)
  simp [best, hne]

theorem best_nonneg {x : Fin n → ℝ} (h : ∀ i, 0 ≤ x i) : 0 ≤ best x := by
  by_cases hne : (univ : Finset (Fin n)).Nonempty
  · obtain ⟨i, _⟩ := hne
    exact (h i).trans (le_best x i)
  simp [best, hne]

/-- The expected maximum of the independent rounded samples tends to the
benchmark even for unbounded offers. -/
theorem limit_prophet (I : Instance n) :
    Tendsto (fun j ↦ ∫ x, best (truncate j x) ∂Measure.pi I.law) atTop (𝓝 (prophet I)) := by
  refine integral_tendsto_of_tendsto_of_monotone (f := fun j x ↦ best (truncate j x))
    (fun j ↦ I.finite.mono' (best_continuous.measurable.comp
      (truncate_measurable j)).aestronglyMeasurable ?_) I.finite ?_ ?_
  · filter_upwards [ae_nonneg I] with x hx
    rw [Real.norm_of_nonneg (best_nonneg (x := truncate j x) (fun i ↦ cut_nonneg j _))]
    exact best_mono fun i ↦ cut_le j (hx i)
  · filter_upwards [ae_nonneg I] with x hx
    exact fun _ _ hab ↦ best_mono fun i ↦ cut_mono (hx i) hab
  · filter_upwards [ae_nonneg I] with x hx
    exact (best_continuous.tendsto x).comp
      (tendsto_pi_nhds.mpr fun i ↦ cut_tendsto (hx i))

/-- Marginal law of the truncated observation. -/
def rounded (I : Instance n) (j : ℕ) (i : Fin n) := (I.law i).map (cut j)

instance rounded_prob (I : Instance n) (j : ℕ) (i : Fin n) :
    IsProbabilityMeasure (rounded I j i) := by
  constructor
  rw [rounded, Measure.map_apply (cut_measurable j) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

theorem rounded_finite (I : Instance n) (j : ℕ) :
    ∃ J : ProphetSeparation.Instance n, ∀ i, Represents (rounded I j i) (J i) := by
  let S := (range (j * 2 ^ j + 1)).image fun u : ℕ ↦ (u : ℝ) / 2 ^ j
  have hs (i : Fin n) : ∀ᵐ x ∂rounded I j i, x ∈ S := by
    apply (ae_map_iff (cut_measurable j).aemeasurable S.finite_toSet.measurableSet).mpr
    refine Eventually.of_forall fun x ↦ ?_
    change cut j x ∈ S
    apply mem_image.mpr
    exact ⟨_, mem_range.mpr (Nat.lt_succ_of_le (min_le_right ⌊x * 2 ^ j⌋₊ _)), rfl⟩
  have hp (x : ℝ) (hx : x ∈ S) : 0 ≤ x := by
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    positivity
  exact ⟨fun i ↦ (finite_law S (hs i) hp).choose, fun i ↦ (finite_law S (hs i) hp).choose_spec⟩

theorem rounded_prophet (I : Instance n) (j : ℕ) {J : ProphetSeparation.Instance n}
    (h : ∀ i, Represents (rounded I j i) (J i)) :
    ProphetSeparation.prophet J = ∫ x, best (truncate j x) ∂Measure.pi I.law := by
  have hi : ∀ i, SigmaFinite ((I.law i).map (cut j)) :=
    fun i ↦ inferInstanceAs (SigmaFinite (rounded I j i))
  have hm : (Measure.pi I.law).map (truncate j) = Measure.pi (rounded I j) :=
    Measure.pi_map_pi (μ := I.law) (f := fun _ ↦ cut j)
      (fun _ ↦ (cut_measurable j).aemeasurable)
  rw [ProphetSeparation.prophet, ← joint_eq h, ← hm]
  exact integral_map (truncate_measurable j).aemeasurable
    best_continuous.measurable.aestronglyMeasurable

theorem rounded_bellman (I : Instance n) (j : ℕ) {J : ProphetSeparation.Instance n}
    (h : ∀ i, Represents (rounded I j i) (J i)) (k : ℕ) (S : Finset (Fin n)) :
    ProphetSeparation.bellman J k S ≤ bellman I k S := by
  induction k generalizing S with
  | zero => exact le_rfl
  | succ k ih =>
    rw [ProphetSeparation.bellman, ProphetSeparation.nextMean, bellman, nextMean]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
    rw [← (h i).integral, rounded, integral_map
      (f := fun v ↦ max v (ProphetSeparation.bellman J k (S.erase i)))
      (cut_measurable j).aemeasurable
      (measurable_id.max measurable_const).aestronglyMeasurable]
    refine integral_mono_of_nonneg (Eventually.of_forall fun v ↦
      (cut_nonneg j v).trans (le_max_left _ _)) (integrable_step I i _) ?_
    filter_upwards [I.nonneg i] with v hv
    exact max_le_max (cut_le j hv) (ih _)

end General


/-- Transfer any uniform finite-support guarantee to independent known nonnegative
laws with finite expected maximum, in uniform order without replacement. No
density or boundedness condition is imposed and the constant is arbitrary. -/
theorem transfer {c : ℝ} (h : ∀ {m : ℕ}, 0 < m → ∀ J : Instance m, c * prophet J ≤ online J)
    {n : ℕ} (hn : 0 < n) (I : General.Instance n) :
    c * General.prophet I ≤ General.online I := by
  refine le_of_tendsto ((General.limit_prophet I).const_mul c)
    (Filter.Eventually.of_forall fun j ↦ ?_)
  obtain ⟨J, hJ⟩ := General.rounded_finite I j
  rw [← General.rounded_prophet I j hJ]
  exact (h hn J).trans (General.rounded_bellman I j hJ n Finset.univ)

/-- For the full-information game the finite-support and general infima coincide. -/
theorem c_adaptive_eq_c_finite : c_adaptive = c_finite := by
  apply le_antisymm c_adaptive_le_c_finite
  apply le_c_adaptive
  apply transfer
  intro n hn I
  rcases le_or_gt (prophet I) 0 with hp | hp
  · have h0 : 0 ≤ c_finite := le_c_finite fun _ J ↦ by rw [zero_mul]; exact online_nonneg J
    exact (mul_nonpos_of_nonneg_of_nonpos h0 hp).trans (online_nonneg I)
  exact (le_div_iff₀ hp).mp (c_finite_le I hn hp)

end ProphetSeparation

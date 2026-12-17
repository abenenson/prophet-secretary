module

public import ProphetSeparation.Window.Variation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional continuation values

Before expiry the conditional mean is continuous and nonincreasing.
Dividing by remaining time gives a nondecreasing function. This
applies also when one extra label is conditioned to be present.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date Clock
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n) (a : Rule n) (U : Finset (Fin n))
variable (f : Finset (Fin n) → ℝ) {s t : ℝ}

/-- Mean over remaining subsets conditional on no trigger in the family. -/
def liveMean (t : ℝ) := total I a U f t / stock I a U t

theorem liveMean_zero : liveMean I a U f 0 = f U := by
  rw [liveMean, total_zero, stock_zero, div_one]

theorem total_live (ht : t ∈ Ico (0 : ℝ) 1) :
    total I a U f t = stock I a U t * liveMean I a U f t := by
  exact (mul_div_cancel₀ _ (stock_pos I a U ht).ne').symm

theorem live_mono {g : Finset (Fin n) → ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ∀ S ⊆ U, f S ≤ g S) : liveMean I a U f t ≤ liveMean I a U g t := by
  exact div_le_div_of_nonneg_right (total_mono I a U f ht h) (stock_nn I a U ht)

theorem cont_live : ContinuousOn (liveMean I a U f) (Ico (0 : ℝ) 1) := by
  exact (cont_total I a U f).continuousOn.div (cont_stock I a U).continuousOn
    fun _ ht ↦ (stock_pos I a U ht).ne'

def velocity (t : ℝ) := (∑ i ∈ U, speed I a U f i t) / stock I a U t ^ 2

theorem live_deriv (ht : t ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt (liveMean I a U f) (velocity I a U f t) (Ici t) t := by
  convert (drift_deriv I a U f t).fun_div (stock_drift I a U t) (stock_pos I a U ht).ne' using 1
  · rfl
  simp only [velocity, speed, sum_sub_distrib, ← mul_sum]
  ring

/-- A bound on the sum of single deletions, required on each subgame. -/
def Controlled (U : Finset (Fin n)) (f : Finset (Fin n) → ℝ) : Prop :=
  Monotone f ∧ ∀ S ⊆ U, ∑ i ∈ S, (f S - f (S.erase i)) ≤ f S

theorem controlled_value : Controlled U (value I) := by
  exact ⟨fun _ _ h ↦ value_mono I h, fun S _ ↦ drops I S⟩

theorem controlled_insert {j : Fin n} (hj : j ∉ U) :
    Controlled U (fun S ↦ value I (insert j S)) := by
  refine ⟨fun _ _ h ↦ value_mono I (insert_subset_insert j h), fun S hS ↦ ?_⟩
  refine le_trans ?_ (drops I (insert j S))
  rw [sum_insert (notMem_mono hS hj)]
  refine le_add_of_nonneg_of_le (sub_nonneg.mpr (value_erase _ _ _)) ?_
  refine sum_le_sum fun i hi ↦ ?_
  rw [erase_insert_of_ne (ne_of_mem_of_not_mem (hS hi) hj).symm]

theorem live_slope (hf : Controlled U f) (ht : t ∈ Ico (0 : ℝ) 1) :
    0 ≤ (1 - t) * velocity I a U f t + liveMean I a U f t := by
  have ht' := Set.Ico_subset_Icc_self ht
  have hs := sum_le_sum (fun i hi ↦ (speed_bounds I a U f hf.1 ht' i hi).1)
  rw [sum_neg_distrib, ← mul_sum] at hs
  have hd : (1 - t) * ∑ i ∈ U, changeOn I a U f i t ≤ total I a U f t := by
    rw [weighted_drops]
    exact total_mono I a U _ ht' hf.2
  have h0 := stock_pos I a U ht
  unfold velocity liveMean
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hd h0.le,
    mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ht.2.le)]

theorem live_anti (hm : Monotone f) :
    AntitoneOn (liveMean I a U f) (Ico (0 : ℝ) 1) := by
  intro s hs t ht hst
  have hsub : Icc s t ⊆ Ico (0 : ℝ) 1 :=
    fun _ h ↦ ⟨hs.1.trans h.1, h.2.trans_lt ht.2⟩
  refine image_le_of_deriv_right_le_deriv_boundary (a := s) (b := t)
    ((cont_live I a U f).mono hsub)
    (fun u hu ↦ live_deriv I a U f (hsub (Set.Ico_subset_Icc_self hu)))
    (B := fun _ ↦ liveMean I a U f s) le_rfl continuousOn_const
    (fun u _ ↦ hasDerivWithinAt_const u (Ici u) _) ?_ ⟨hst, le_rfl⟩
  intro u hu
  have h := Set.Ico_subset_Icc_self (hsub (Set.Ico_subset_Icc_self hu))
  exact div_nonpos_of_nonpos_of_nonneg
    (sum_nonpos fun i hi ↦ (speed_bounds I a U f hm h i hi).2) (sq_nonneg _)

theorem live_ratio (hf : Controlled U f) :
    MonotoneOn (fun u ↦ liveMean I a U f u / (1-u)) (Ico (0 : ℝ) 1) := by
  intro s hs t ht hst
  have hsub : Icc s t ⊆ Ico (0 : ℝ) 1 :=
    fun _ h ↦ ⟨hs.1.trans h.1, h.2.trans_lt ht.2⟩
  have hn (u) (hu : u ∈ Icc s t) : 1-u ≠ 0 := (sub_pos.mpr (hsub hu).2).ne'
  refine image_le_of_deriv_right_le_deriv_boundary (a := s) (b := t)
    (f := fun _ ↦ liveMean I a U f s / (1-s)) continuousOn_const
    (fun u _ ↦ hasDerivWithinAt_const u (Ici u) _)
    (B := fun u ↦ liveMean I a U f u / (1-u)) le_rfl
    (((cont_live I a U f).mono hsub).div (by fun_prop) hn)
    (fun u hu ↦ (live_deriv I a U f (hsub (Set.Ico_subset_Icc_self hu))).fun_div
      (((hasDerivAt_id' u).const_sub (1 : ℝ)).hasDerivWithinAt) (hn u (Set.Ico_subset_Icc_self hu)))
    ?_ ⟨hst, le_rfl⟩
  intro u hu
  refine div_nonneg ?_ (sq_nonneg _)
  linarith [live_slope I a U f hf (hsub (Set.Ico_subset_Icc_self hu))]

theorem live_bounds (hf : Controlled U f) (hs : 0 ≤ s) (ht : t < 1) (hst : s ≤ t) :
    liveMean I a U f t ≤ liveMean I a U f s ∧
    (1-t) * liveMean I a U f s ≤ (1-s) * liveMean I a U f t := by
  have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs, hst.trans_lt ht⟩
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨hs.trans hst, ht⟩
  refine ⟨live_anti I a U f hf.1 hs' ht' hst, ?_⟩
  have h := (div_le_div_iff₀ (sub_pos.mpr hs'.2) (sub_pos.mpr ht)).mp
    (live_ratio I a U f hf hs' ht' hst)
  rwa [mul_comm, mul_comm (liveMean I a U f t)] at h

theorem live_le (hm : Monotone f) (ht : t ∈ Ico (0 : ℝ) 1) :
    liveMean I a U f t ≤ f U := by
  simpa only [liveMean_zero] using live_anti I a U f hm
    (show (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 from ⟨le_rfl, zero_lt_one⟩) ht ht.1

theorem live_ge (hf : Controlled U f) (ht : t ∈ Ico (0 : ℝ) 1) :
    (1-t) * f U ≤ liveMean I a U f t := by
  simpa only [liveMean_zero, sub_zero, one_mul] using
    (live_bounds I a U f hf le_rfl ht.2 ht.1).2

/-- The change in either direction is bounded using the remaining time
at the reference point. -/
theorem live_lipschitz (hf : Controlled U f) (hu : f U ≤ 1)
    (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) :
    (1-s) * |liveMean I a U f t - liveMean I a U f s| ≤ |t-s| := by
  rcases le_total s t with h | h
  · obtain ⟨h₁, h₂⟩ := live_bounds I a U f hf hs.1 ht.2 h
    rw [abs_of_nonpos (sub_nonpos.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [mul_le_mul_of_nonneg_left ((live_le I a U f hf.1 hs).trans hu)
      (sub_nonneg.mpr h)]
  · obtain ⟨h₁, h₂⟩ := live_bounds I a U f hf ht.1 hs.2 h
    rw [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [mul_le_mul_of_nonneg_left ((live_le I a U f hf.1 hs).trans hu)
      (sub_nonneg.mpr h)]

end ProphetSeparation.Window

module

public import ProphetSeparation.WidthBarrier.Flow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Survival of a finite family of independent qualifying events

For a fixed suffix and a fixed sure date, an ordinary label contributes
a qualifying density and a payment density. The dependence on the sure
date is a parameter. Products exclude the current label when computing
the contribution of a first qualification.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open MeasureTheory Set
variable {ι : Type*} [DecidableEq ι] {t : ℝ}

/-- Probability of no qualification by a single label between t and u. -/
def quiet (t : ℝ) (a : ℝ → ℝ) (u : ℝ) := 1 - ∫ v in t..u, a v

/-- Joint survival up to u, with the sure event handled separately. -/
def survival (A : Finset ι) (t : ℝ) (a : ι → ℝ → ℝ) (u : ℝ) :=
  ∏ i ∈ A, quiet t (a i) u

/-- Sum of the conditional rates, for events or for payments. -/
def hazard (A : Finset ι) (t : ℝ) (a w : ι → ℝ → ℝ) (u : ℝ) :=
  ∑ i ∈ A, w i u / quiet t (a i) u

/-- Density without denominators, evaluated even if survival vanishes. -/
def firstDensity (A : Finset ι) (t : ℝ) (a w : ι → ℝ → ℝ) (u : ℝ) :=
  ∑ i ∈ A, survival (A.erase i) t a u * w i u


theorem quiet_bounds {f : ℝ → ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hi : IntervalIntegrable f volume t 1) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ u ∈ Icc t 1, f u ∈ Icc 0 L) {u : ℝ} (hu : u ∈ Icc t 1) :
    quiet t f u ∈ Icc (1-L) 1 := by
  have hm : Icc t u ⊆ Icc t 1 := Icc_subset_Icc le_rfl hu.2
  have hi' : IntervalIntegrable f volume t u := hi.mono_set (by
    rwa [uIcc_of_le hu.1,uIcc_of_le ht.2])
  constructor
  · refine sub_le_sub_left ?_ _
    calc
      _ ≤ ∫ _ in t..u, L :=
        intervalIntegral.integral_mono_on hu.1 hi' intervalIntegrable_const
          fun x hx ↦ (hf x (hm hx)).2
      _ ≤ L := by
        rw [intervalIntegral.integral_const,smul_eq_mul]
        exact mul_le_of_le_one_left hL ((sub_le_self _ ht.1).trans hu.2)
  exact sub_le_self _ (intervalIntegral.integral_nonneg hu.1 fun x hx ↦ (hf x (hm hx)).1)

theorem quiet_ac {f : ℝ → ℝ} (hi : IntervalIntegrable f volume t 1) :
    AbsolutelyContinuousOnInterval (quiet t f) t 1 :=
  (LipschitzWith.const (1:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval.sub
    (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)

variable {a w : ι → ℝ → ℝ} {A : Finset ι}

theorem survival_ac (ha : ∀ i ∈ A, IntervalIntegrable (a i) volume t 1) :
    AbsolutelyContinuousOnInterval (survival A t a) t 1 := by
  induction A using Finset.induction_on with
  | empty =>
    unfold survival
    simp only [Finset.prod_empty]
    exact (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert i s hi ih =>
    have he : survival (insert i s) t a = quiet t (a i) * survival s t a :=
      funext fun x ↦ Finset.prod_insert hi
    rw [he]
    exact (quiet_ac (ha i (by simp))).mul (ih fun j hj ↦ ha j (by simp [hj]))

omit [DecidableEq ι] in
theorem survival_initial (A : Finset ι) (t : ℝ) (a : ι → ℝ → ℝ) :
    survival A t a t = 1 := by simp [survival,quiet]

theorem hazard_mul (w : ι → ℝ → ℝ) {u : ℝ} (hq : ∀ i ∈ A, 0 < quiet t (a i) u) :
    survival A t a u * hazard A t a w u = firstDensity A t a w u := by
  rw [hazard,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [survival,← Finset.mul_prod_erase _ _ hi, survival]
  field_simp [(hq i hi).ne']

theorem survival_deriv (ha : ∀ i ∈ A, IntervalIntegrable (a i) volume t 1) :
    ∀ᵐ u : ℝ, u ∈ uIcc t 1 →
      HasDerivAt (survival A t a) (-firstDensity A t a a u) u := by
  have hd (i : A) : ∀ᵐ u : ℝ, u ∈ uIcc t 1 → HasDerivAt (quiet t (a i)) (-(a i u)) u := by
    filter_upwards [(ha i i.property).ae_hasDerivAt_integral] with u hu hx
    exact (hu hx t left_mem_uIcc).const_sub 1
  filter_upwards [ae_all_iff.mpr hd] with u hu hx
  have h := HasDerivAt.finsetProd (f := fun i ↦ quiet t (a i)) (u := A) (f' := fun i ↦ -a i u)
    fun i hi ↦ hu ⟨i,hi⟩ hx
  simp only [Finset.prod_fn, smul_eq_mul, mul_neg,
    Finset.sum_neg_distrib] at h
  exact h

theorem hazard_deriv (ha : ∀ i ∈ A, IntervalIntegrable (a i) volume t 1)
    (hq : ∀ u ∈ Icc t 1, ∀ i ∈ A, 0 < quiet t (a i) u) :
    ∀ᵐ u : ℝ, u ∈ Ioo t 1 →
      HasDerivAt (survival A t a) (-(survival A t a u * hazard A t a a u)) u := by
  filter_upwards [survival_deriv ha] with u hu hx
  rw [hazard_mul _ (hq u (Ioo_subset_Icc_self hx))]
  exact hu (Icc_subset_uIcc (Ioo_subset_Icc_self hx))

theorem firstDensity_integrable (ha : ∀ i ∈ A, IntervalIntegrable (a i) volume t 1)
    (hw : ∀ i ∈ A, IntervalIntegrable (w i) volume t 1) :
    IntervalIntegrable (firstDensity A t a w) volume t 1 := by
  have hi (i) (hi : i ∈ A) : IntervalIntegrable
      (fun u ↦ survival (A.erase i) t a u * w i u) volume t 1 :=
    (hw i hi).continuousOn_mul
      (survival_ac (fun j hj ↦ ha j (Finset.mem_of_mem_erase hj))).continuousOn
  unfold firstDensity
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum A hi

theorem survival_hazard_integrable (ht : t ≤ 1)
    (ha : ∀ i ∈ A, IntervalIntegrable (a i) volume t 1)
    (hw : ∀ i ∈ A, IntervalIntegrable (w i) volume t 1)
    (hq : ∀ u ∈ Icc t 1, ∀ i ∈ A, 0 < quiet t (a i) u) :
    IntervalIntegrable (fun u ↦ survival A t a u * hazard A t a w u) volume t 1 := by
  refine (firstDensity_integrable ha hw).congr ?_
  rw [uIoc_of_le ht]
  exact fun u hu ↦ (hazard_mul w (hq u (Ioc_subset_Icc_self hu))).symm

private lemma log_ac {P : ℝ → ℝ} (hp : AbsolutelyContinuousOnInterval P t 1)
    (hpos : ∀ u ∈ uIcc t 1, 0 < P u) :
    AbsolutelyContinuousOnInterval (Real.log ∘ P) t 1 := by
  have hd : ContDiffOn ℝ 1 Real.log (P '' uIcc t 1) := by
    apply Real.contDiffOn_log.mono
    rintro _ ⟨u,hu,rfl⟩
    exact (hpos u hu).ne'
  have hv := (isPreconnected_Icc.image P hp.continuousOn).convex
  obtain ⟨K,hK⟩ := hd.exists_lipschitzOnWith (by decide) hv
    (isCompact_Icc.image_of_continuousOn hp.continuousOn)
  exact hK.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hp

/-- Finite survival equals the exponential of the negative integrated
hazard. The strict lower bound on each factor excludes zero denominators. -/
theorem survival_exp (ht : t ≤ 1) (ha : ∀ i ∈ A, IntervalIntegrable (a i) volume t 1)
    (hq : ∀ u ∈ Icc t 1, ∀ i ∈ A, 0 < quiet t (a i) u)
    {x : ℝ} (hx : x ∈ Icc t 1) :
    survival A t a x = Real.exp (-(∫ u in t..x, hazard A t a a u)) := by
  have hp (u) (hu : u ∈ Icc t 1) : 0 < survival A t a u := Finset.prod_pos (hq u hu)
  have hs : uIcc t x ⊆ uIcc t 1 := by
    rw [uIcc_of_le ht,uIcc_of_le hx.1]
    exact Icc_subset_Icc le_rfl hx.2
  have hl := (log_ac (survival_ac ha) (by rw [uIcc_of_le ht]; exact hp)).mono hs
  have he : (∫ u in t..x, hazard A t a a u) =
      ∫ u in t..x, -deriv (Real.log ∘ survival A t a) u := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hazard_deriv ha hq,volume.ae_ne (1:ℝ)] with u hu hne hx'
    rw [uIoc_of_le hx.1] at hx'
    have hi : u ∈ Ioo t 1 := ⟨hx'.1,(hx'.2.trans hx.2).lt_of_ne hne⟩
    have hne' := (hp u (Ioo_subset_Icc_self hi)).ne'
    rw [Function.comp_def, ((hu hi).log hne').deriv]
    field_simp
  rw [he,intervalIntegral.integral_neg,neg_neg,hl.integral_deriv_eq_sub]
  simp [survival_initial,Real.exp_log (hp x hx)]

section Telescope
variable (g : RunningGame) (ht : t ∈ Icc (0:ℝ) 1)
    (ha : ∀ i ∈ A, IntervalIntegrable (a i) volume t 1)
    (hw : ∀ i ∈ A, IntervalIntegrable (w i) volume t 1)
    (hq : ∀ u ∈ Icc t 1, ∀ i ∈ A, 0 < quiet t (a i) u)
include ht ha hw hq

/-- After the sure date s, use the original survival from t, including
the condition that no ordinary offer was taken before s. -/
theorem after_sure {s : ℝ} (hs : s ∈ Icc t 1) :
    (∫ u in s..1, firstDensity A t a w u) = survival A t a s * g.X (1-s) +
      ∫ u in s..1, survival A t a u *
        g.discrepancy (hazard A t a a) (hazard A t a w) u (g.X (1-u)) := by
  have hsub : uIcc s 1 ⊆ uIcc t 1 := by
    rw [uIcc_of_le hs.2,uIcc_of_le ht.2]
    exact Icc_subset_Icc hs.1 le_rfl
  have hd := (hazard_deriv ha hq).mono fun u hu (hx : u ∈ Ioo s 1) ↦
    hu ⟨hs.1.trans_lt hx.1,hx.2⟩
  rw [← g.post_balance ⟨ht.1.trans hs.1,hs.2⟩ ((survival_ac ha).mono hsub)
    hd ((survival_hazard_integrable ht.2 ha hw hq).mono_set hsub)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hs.2]
  exact fun u hu ↦ (hazard_mul w (hq u ⟨hs.1.trans hu.1,hu.2⟩)).symm

/-- Integrated pending balance. The maximum accounts for the sure decision
and the post-sure potential at the boundary. -/
theorem before_sure :
    (∫ u in t..1, (1-u)*firstDensity A t a w u + survival A t a u*max g.a (g.X (1-u))) =
      g.weighted (1-t) + ∫ u in t..1, (1-u)*survival A t a u *
        g.discrepancy (hazard A t a a) (hazard A t a w) u (g.Y (1-u)) := by
  have he := g.pre_balance ht (survival_ac ha) (hazard_deriv ha hq)
    (survival_hazard_integrable ht.2 ha hw hq)
  rw [survival_initial,one_mul] at he
  rw [← he]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.2]
  intro u hu
  dsimp
  rw [hazard_mul w (hq u hu)]

end Telescope
end ProphetSeparation.WidthBarrier

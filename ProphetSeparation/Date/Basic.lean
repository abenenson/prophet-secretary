module

public import ProphetSeparation.First
public import ProphetSeparation.Soundness
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independent uniform arrival dates

Conditional on the shared seed, `Rule.accept` is the probability of eligibility
given a label, value and arrival date. Draws of dates and local coins are
independent across labels. Dates have density one on the unit interval.
`survive` is a one-label probability. Independence gives the product in
`select` for the chance that all other labels have passed without a trigger.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Date

open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

/-- Regularity of the time functions used for right differentiation.
This allows jumps at the left endpoints of the time bins. -/
structure Regular (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  right : ∀ t, ContinuousWithinAt f (Ici t) t
  bounded : ∀ a b : ℝ, ∃ C, ∀ t ∈ uIcc a b, ‖f t‖ ≤ C

variable {f g : ℝ → ℝ}

theorem regular_of_continuous (h : Continuous f) : Regular f := by
  exact ⟨h.measurable, fun t ↦ h.continuousWithinAt, fun a b ↦
    isCompact_uIcc.exists_bound_of_continuousOn h.continuousOn⟩

theorem reg_const (c : ℝ) : Regular (fun _ ↦ c) := by
  exact regular_of_continuous continuous_const

theorem Regular.add (hf : Regular f) (hg : Regular g) : Regular fun t ↦ f t + g t := by
  refine ⟨hf.meas.add hg.meas, fun t ↦ (hf.right t).add (hg.right t), ?_⟩
  intro a b
  obtain ⟨A, hA⟩ := hf.bounded a b
  obtain ⟨B, hB⟩ := hg.bounded a b
  exact ⟨A + B, fun t ht ↦ (norm_add_le _ _).trans (add_le_add (hA t ht) (hB t ht))⟩

theorem Regular.mul (hf : Regular f) (hg : Regular g) : Regular fun t ↦ f t * g t := by
  refine ⟨hf.meas.mul hg.meas, fun t ↦ (hf.right t).mul (hg.right t), ?_⟩
  intro a b
  obtain ⟨A, hA⟩ := hf.bounded a b
  obtain ⟨B, hB⟩ := hg.bounded a b
  exact ⟨A * B, fun t ht ↦ (norm_mul_le _ _).trans
    (mul_le_mul (hA t ht) (hB t ht) (norm_nonneg _) ((norm_nonneg _).trans (hA t ht)))⟩

theorem Regular.sub (hf : Regular f) (hg : Regular g) : Regular fun t ↦ f t - g t := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add ((reg_const (-1)).mul hg)

theorem reg_sum {ι : Type*} {s : Finset ι} {F : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, Regular (F i)) : Regular fun t ↦ ∑ i ∈ s, F i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using reg_const 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add
      (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem reg_prod {ι : Type*} {s : Finset ι} {F : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, Regular (F i)) : Regular fun t ↦ ∏ i ∈ s, F i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using reg_const 1
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul
      (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem reg_mean (L : Law) {F : ℝ → ℝ → ℝ} (h : ∀ v ∈ L.support, Regular (F v)) :
    Regular fun t ↦ L.mean fun v ↦ F v t := by
  exact reg_sum fun v hv ↦ (reg_const _).mul (h v hv)

theorem Regular.int (hf : Regular f) (a b : ℝ) : IntervalIntegrable f volume a b := by
  obtain ⟨C, h⟩ := hf.bounded a b
  exact (intervalIntegrable_iff').mpr (IntegrableOn.of_bound isCompact_uIcc.measure_lt_top
    hf.meas.aestronglyMeasurable C ((ae_restrict_mem measurableSet_uIcc).mono h))

theorem Regular.primitive (hf : Regular f) (a : ℝ) :
    Continuous fun t ↦ ∫ u in a..t, f u := by
  exact intervalIntegral.continuous_primitive hf.int a

theorem Regular.deriv (hf : Regular f) (a t : ℝ) :
    HasDerivWithinAt (fun s ↦ ∫ u in a..s, f u) (f t) (Ici t) t := by
  exact intervalIntegral.integral_hasDerivWithinAt_right (hf.int a t)
    hf.meas.stronglyMeasurable.stronglyMeasurableAtFilter
    ((hf.right t).mono Set.Ioi_subset_Ici_self)

/-- Integrate a right derivative through any jumps of the eligibility rate. -/
theorem integrate {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivWithinAt f (g t) (Ici t) t)
    (hg : Regular g) : (∫ t in a..b, g t) = f b - f a := by
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hf
    (fun t ht ↦ (hd t ht).mono Set.Ioi_subset_Ici_self) (hg.int _ _)

/-- A first-eligible rule based on independent uniform dates, with
independent local randomization conditional on the common seed. -/
structure Rule (n : ℕ) where
  accept : Fin n → ℝ → ℝ → ℝ
  bounds : ∀ i v t, accept i v t ∈ Set.Icc (0 : ℝ) 1
  measurable : ∀ i v, Measurable (accept i v)
  right : ∀ i v t, ContinuousWithinAt (accept i v) (Set.Ici t) t

/-- Probability of no trigger by date `t` at one label. -/
def survive (I : Instance n) (a : Rule n) (i : Fin n) (t : ℝ) : ℝ :=
  1 - (I i).mean fun v ↦ ∫ u in (0 : ℝ)..t, a.accept i v u

/-- Selection probability conditional on the label's value. -/
def select (I : Instance n) (a : Rule n) (i : Fin n) (v : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, a.accept i v t * ∏ j ∈ univ.erase i, survive I a j t

/-- Expected payment on a finite-support instance. -/
def payment (I : Instance n) (a : Rule n) : ℝ :=
  ∑ i, (I i).mean fun v ↦ v * select I a i v

/-- Mean stopping time with expiry counted as time one. -/
def wait (I : Instance n) (a : Rule n) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∏ i, survive I a i t

variable (I : Instance n) (a : Rule n)

/-- Probability of rejecting label `i` conditional on arrival at `t`. -/
def pass (i : Fin n) (t : ℝ) : ℝ := (I i).mean fun v ↦ 1 - a.accept i v t

/-- Expected immediate payment conditional on this label and time. -/
def price (i : Fin n) (t : ℝ) : ℝ := (I i).mean fun v ↦ v * a.accept i v t

/-- Probability that the label has arrived and been rejected by date `t`. -/
def gone (i : Fin n) (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, pass I a i u

theorem Rule.reg (i : Fin n) (v : ℝ) : Regular (a.accept i v) := by
  refine ⟨a.measurable i v, a.right i v, fun _ _ ↦ ⟨1, fun t _ ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (a.bounds i v t).1]
  exact (a.bounds i v t).2

theorem reg_pass (i : Fin n) : Regular (pass I a i) := by
  exact reg_mean _ fun v _ ↦ (reg_const _).sub (a.reg i v)

theorem reg_price (i : Fin n) : Regular (price I a i) := by
  exact reg_mean _ fun v _ ↦ (reg_const v).mul (a.reg i v)

theorem cont_gone (i : Fin n) : Continuous (gone I a i) := by
  exact (reg_pass I a i).primitive 0

theorem survive_eq (i : Fin n) (t : ℝ) :
    survive I a i t = 1 - t + gone I a i t := by
  have h (v : ℝ) := (a.reg i v).int 0 t
  unfold survive gone pass Law.mean
  rw [intervalIntegral.integral_finsetSum
    (fun v _ ↦ (((reg_const 1).sub (a.reg i v)).int 0 t).const_mul _)]
  simp only [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (h _), intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul, mul_one, mul_sub, sum_sub_distrib, ← sum_mul, Law.total]
  ring

theorem cont_survive (i : Fin n) : Continuous (survive I a i) := by
  rw [funext (survive_eq I a i)]
  exact (continuous_const.sub continuous_id').add (cont_gone _ _ _)

theorem mean_const (L : Law) (x : ℝ) : L.mean (fun _ ↦ x) = x := by
  rw [Law.mean, ← sum_mul, Law.total, one_mul]

theorem mean_mono (L : Law) (h : ∀ v ∈ L.support, f v ≤ g v) : L.mean f ≤ L.mean g := by
  exact sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (h v hv) (L.mass_nonneg v hv)

theorem mean_nn (L : Law) (h : ∀ v ∈ L.support, 0 ≤ f v) : 0 ≤ L.mean f := by
  exact sum_nonneg fun v hv ↦ mul_nonneg (L.mass_nonneg v hv) (h v hv)

theorem mean_integral (L : Law) (F : ℝ → ℝ → ℝ)
    (h : ∀ v ∈ L.support, Regular (F v)) (s t : ℝ) :
    (∫ u in s..t, L.mean fun v ↦ F v u) = L.mean fun v ↦ ∫ u in s..t, F v u := by
  unfold Law.mean
  rw [intervalIntegral.integral_finsetSum (fun v hv ↦ ((h v hv).int s t).const_mul _)]
  simp only [intervalIntegral.integral_const_mul]

theorem pass_mem (i : Fin n) (t : ℝ) : pass I a i t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨mean_nn _ fun v _ ↦ sub_nonneg.mpr (a.bounds i v t).2, ?_⟩
  exact le_trans (mean_mono _ (fun v _ ↦ sub_le_self (1 : ℝ) (a.bounds i v t).1))
    (mean_const _ 1).le

theorem price_nn (i : Fin n) (t : ℝ) : 0 ≤ price I a i t := by
  exact mean_nn _ fun v hv ↦ mul_nonneg ((I i).value_nonneg v hv) (a.bounds i v t).1

theorem gone_diff (i : Fin n) {s t : ℝ} (hst : s ≤ t) :
    gone I a i t - gone I a i s ∈ Icc (0 : ℝ) (t - s) := by
  have h := reg_pass I a i
  have he := intervalIntegral.integral_add_adjacent_intervals (h.int 0 s) (h.int s t)
  rw [gone, gone, ← he, add_sub_cancel_left]
  refine ⟨intervalIntegral.integral_nonneg hst fun u _ ↦ (pass_mem I a i u).1, ?_⟩
  simpa using intervalIntegral.integral_mono_on hst (h.int s t) intervalIntegrable_const
    (fun u _ ↦ (pass_mem I a i u).2)

theorem gone_zero (i : Fin n) : gone I a i 0 = 0 := by
  simp [gone]

theorem gone_mem (i : Fin n) {t : ℝ} (ht : 0 ≤ t) : gone I a i t ∈ Icc (0 : ℝ) t := by
  simpa only [gone_zero, sub_zero] using gone_diff I a i ht

theorem survive_mem (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    survive I a i t ∈ Icc (1 - t) 1 := by
  rw [survive_eq]
  obtain ⟨h, h'⟩ := gone_mem I a i ht
  exact ⟨le_add_of_nonneg_right h, by linarith⟩

theorem survive_anti (i : Fin n) : Antitone (survive I a i) := by
  intro s t h
  rw [survive_eq, survive_eq]
  linarith only [(gone_diff I a i h).2]

/-- Product of individual survival probabilities over an arbitrary family. -/
def stock (S : Finset (Fin n)) (t : ℝ) : ℝ := ∏ i ∈ S, survive I a i t

theorem cont_stock (S : Finset (Fin n)) : Continuous (stock I a S) := by
  exact continuous_finsetProd _ fun i _ ↦ cont_survive I a i

theorem stock_nn (S : Finset (Fin n)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ stock I a S t := by
  exact prod_nonneg fun i _ ↦ (sub_nonneg.mpr ht.2).trans (survive_mem I a i ht.1).1

/-- Unconditional payment per unit time from the surviving labels in `S`. -/
def density (S : Finset (Fin n)) (t : ℝ) : ℝ :=
  ∑ i ∈ S, price I a i t * stock I a (S.erase i) t

theorem reg_density (S : Finset (Fin n)) : Regular (density I a S) := by
  exact reg_sum fun i _ ↦ (reg_price I a i).mul (regular_of_continuous (cont_stock _ _ _))

theorem payment_eq : payment I a = ∫ t in (0 : ℝ)..1, density I a univ t := by
  unfold density
  have hr (i : Fin n) := regular_of_continuous (cont_stock I a (univ.erase i))
  rw [intervalIntegral.integral_finsetSum
    (fun i _ ↦ ((reg_price I a i).mul (hr i)).int _ _)]
  refine sum_congr rfl fun i _ ↦ ?_
  have hm := mean_integral (I i)
    (fun v u ↦ v * (a.accept i v u * stock I a (univ.erase i) u))
    (fun v _ ↦ (reg_const _).mul ((a.reg i v).mul (hr i))) 0 1
  simp only [intervalIntegral.integral_const_mul] at hm
  refine hm.symm.trans ?_
  simp only [price, Law.mean, sum_mul, mul_assoc]

end ProphetSeparation.Date

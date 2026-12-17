module

public import ProphetSeparation.WidthBarrier.Existence.Directional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Averaging the first variation over the sure date

The formulas `response_eq_score` and `response_price` separate changes to the gain
and to the sure price. Integration by parts accounts for the length of the time
interval during which the sure offer is pending.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open Real MeasureTheory Set Filter Topology
namespace Variation

variable {g : RunningGame} {q : ℝ → ℝ} {C : ℝ}

lemma tail_correction (hq : ContinuousOn q (Icc 0 1)) (hm : Measurable q) :
    IntervalIntegrable (fun x ↦ (∫ h in x..1, q h) - x*q x) volume 0 1 ∧
    (∫ x in (0:ℝ)..1, (∫ h in x..1, q h) - x*q x) = 0 := by
  have hi : IntegrableOn q (uIcc 0 1) volume := by
    rw [uIcc_of_le zero_le_one]
    exact hq.integrableOn_Icc
  have hc := intervalIntegral.continuousOn_primitive_interval_left hi
  constructor
  · apply ContinuousOn.intervalIntegrable
    exact hc.sub (continuousOn_id.mul (by rwa [uIcc_of_le zero_le_one]))
  have h := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (u := fun x ↦ x) (u' := fun _ ↦ 1) (v' := fun x ↦ -q x)
    continuousOn_id hc (fun x _ ↦ hasDerivAt_id' x) (fun x hx ↦ ?_)
    intervalIntegrable_const hi.intervalIntegrable.neg
  · simpa [sub_eq_add_neg] using h
  · rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
    exact intervalIntegral.integral_hasDerivAt_left
      ((hq.mono (Icc_subset_Icc hx.1.le le_rfl)).intervalIntegrable_of_Icc hx.2.le)
      hm.stronglyMeasurable.stronglyMeasurableAtFilter (hq.continuousAt (Icc_mem_nhds hx.1 hx.2))

/-- Average contribution of a gain perturbation, weighted by survival to its test date. -/
def score (g : RunningGame) (q : ℝ → ℝ) :=
  ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, survives g s t * q (threshold g s t)

lemma reverse_time (f : ℝ → ℝ) :
    (∫ t in (0:ℝ)..1, f (1-t)) = ∫ t in (0:ℝ)..1, f t := by
  simpa only [sub_self, sub_zero] using
    intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1) f 1

lemma flip_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 1-t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

lemma threshold_nn (g : RunningGame) (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ threshold g s t := by
  unfold threshold
  split
  · exact (g.Y_bounds (flip_mem ht)).1
  · exact (g.X_bounds (flip_mem ht)).1

lemma kernel_bound (g : RunningGame) (hb : ∀ z, 0 ≤ z → |q z| ≤ C)
    (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖survives g s t * q (threshold g s t)‖ ≤ C := by
  have h := survives_bounds g s ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) h.2).trans (hb _ (threshold_nn g s ht))

lemma kernel_meas (g : RunningGame) (hm : Measurable q) :
    Measurable (fun p : ℝ × ℝ ↦ survives g p.1 p.2 * q (threshold g p.1 p.2)) :=
  (survives_measurable g).mul (hm.comp (threshold_measurable g))

lemma conditional_int (g : RunningGame) (hm : Measurable q) (hb : ∀ z, 0 ≤ z → |q z| ≤ C) :
    IntervalIntegrable (fun x ↦ ∫ t in (0:ℝ)..1,
      survives g (1-x) t * q (threshold g (1-x) t)) volume 0 1 := by
  have h := (kernel_meas g hm).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0:ℝ) 1))
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegrable_iff]
  apply IntegrableOn.of_bound measure_Ioc_lt_top
    (h.measurable.comp (measurable_const.sub measurable_id')).aestronglyMeasurable C
  refine ae_of_all _ fun x ↦ ?_
  dsimp only [Function.comp_apply, Pi.sub_apply]
  rw [← intervalIntegral.integral_of_le zero_le_one]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (f := fun t ↦ survives g (1-x) t * q (threshold g (1-x) t))
    (C := C) (by rw [uIoc_of_le zero_le_one]; exact fun _ ht ↦
      kernel_bound g hb _ (Ioc_subset_Icc_self ht))

lemma conditional_eq (g : RunningGame) (hq : Continuous q)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, survives g (1-x) t * q (threshold g (1-x) t)) =
      pathSurvival g g.Y x 1 * (if g.X x < g.a then 0
        else pathValue g g.X (fun r ↦ q (g.X r)) x) +
      ∫ h in x..1, pathSurvival g g.Y h 1 * q (g.Y h) := by
  let f := fun t ↦ survives g (1-x) t * q (threshold g (1-x) t)
  let r := fun h ↦ pathSurvival g g.Y h 1 * q (g.Y h)
  let l := fun h ↦ if g.X x < g.a then 0 else
    pathSurvival g g.Y x 1 * (pathSurvival g g.X h x * q (g.X h))
  have hr : EqOn (fun h ↦ f (1-h)) r (uIoo x 1) := by
    rw [uIoo_of_le hx.2]
    intro h hh
    have hb : h ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans hh.1.le, hh.2.le⟩
    dsimp only [f, r]
    rw [survives_pending g hb hh.1.le, threshold,
      ite_eq_left (sub_le_sub_left hh.1.le 1), sub_sub_cancel]
  have hl : EqOn (fun h ↦ f (1-h)) l (uIoo 0 x) := by
    rw [uIoo_of_le hx.1]
    intro h hh
    dsimp only [f, l]
    split
    · next ha => rw [survives_stopped g hh.2 ha, zero_mul]
    · next ha =>
        rw [survives_rejected g hx (Ioo_subset_Icc_self hh) (le_of_not_gt ha), threshold,
          ite_eq_right (not_le.mpr (sub_lt_sub_left hh.2 1)), sub_sub_cancel, mul_assoc]
  have il : IntervalIntegrable l volume 0 x := by
    unfold l
    by_cases ha : g.X x < g.a
    · simp only [ha, ↓reduceIte]
      exact intervalIntegrable_const
    simp only [ha, ↓reduceIte]
    have sub : Icc 0 x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hx.2
    exact (continuousOn_const.mul ((kernel_cont g (X_meas g) x).continuousOn.mul
      (hq.comp_continuousOn (g.alone_equation.2.mono sub)))).intervalIntegrable_of_Icc hx.1
  have ir : IntervalIntegrable r volume x 1 :=
    ((kernel_cont g (Y_meas g) 1).continuousOn.mul (hq.comp_continuousOn
      (g.Y_continuous.mono (Icc_subset_Icc hx.1 le_rfl)))).intervalIntegrable_of_Icc hx.2
  rw [← reverse_time f, ← intervalIntegral.integral_add_adjacent_intervals
    (il.congr_uIoo hl.symm) (ir.congr_uIoo hr.symm), intervalIntegral.integral_congr_uIoo hl,
    intervalIntegral.integral_congr_uIoo hr]
  unfold l
  by_cases ha : g.X x < g.a <;> simp [ha, r, pathValue, intervalIntegral.integral_const_mul]

/-- The forcing response equals the survival-weighted stream contribution. -/
theorem response_eq_score (g : RunningGame) (hq : Continuous q)
    (hb : ∀ z, 0 ≤ z → |q z| ≤ C) : response g 0 q = score g q := by
  let r := fun h ↦ pathSurvival g g.Y h 1 * q (g.Y h)
  have hr : ContinuousOn r (Icc 0 1) :=
    (kernel_cont g (Y_meas g) 1).continuousOn.mul (hq.comp_continuousOn g.Y_continuous)
  have hm : Measurable r := (kernel_cont g (Y_meas g) 1).measurable.mul
    (hq.measurable.comp (Y_meas g))
  obtain ⟨hi, he⟩ := tail_correction hr hm
  have hd := intervalIntegral.integral_sub (conditional_int g hq.measurable hb) hi
  rw [he, sub_zero, reverse_time (fun s ↦ ∫ t in (0:ℝ)..1,
    survives g s t * q (threshold g s t))] at hd
  refine Eq.trans ?_ hd
  unfold response pathValue
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  dsimp only
  rw [conditional_eq g hq hx]
  dsimp only [r, pathValue]
  ring

lemma sure_time (o : Optimum) : o.A ∈ Icc (0:ℝ) 1 :=
  ⟨o.sure.1.le, o.sure.2.trans (by norm_num)⟩

/-- The sure price exceeds the continuation value exactly before the crossing in
remaining time. -/
lemma sure_iff (o : Optimum) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    o.g.X x < o.g.a ↔ x < o.A := by
  rw [← o.crossing]
  exact (strictX o.drift_pos).lt_iff_lt hx (sure_time o)

lemma sure_positive (o : Optimum) : 0 < o.g.a := by
  simpa [o.g.X_zero] using (sure_iff o 0 (left_mem_Icc.mpr zero_le_one)).mpr o.sure.1

/-- The sure-price variation only integrates until the sure crossing. -/
theorem response_price (o : Optimum) (α : ℝ) : response o.g α (fun _ ↦ 0) =
    (∫ x in (0:ℝ)..o.A, survives o.g (1-x) (1-x)) * α := by
  let f := fun x ↦ pathSurvival o.g o.g.Y x 1 * (if o.g.X x < o.g.a then α else 0)
  have ha := sure_time o
  have hl : EqOn f (fun x ↦ pathSurvival o.g o.g.Y x 1 * α) (uIoo 0 o.A) := by
    rw [uIoo_of_le ha.1]
    intro x hx
    have h : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le, hx.2.le.trans ha.2⟩
    dsimp only [f]
    rw [ite_eq_left ((sure_iff o x h).mpr hx.2)]
  have hr : EqOn f (fun _ ↦ 0) (uIoo o.A 1) := by
    rw [uIoo_of_le ha.2]
    intro x hx
    have h : x ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans hx.1.le, hx.2.le⟩
    dsimp only [f]
    rw [ite_eq_right (mt (sure_iff o x h).mp (not_lt.mpr hx.1.le)), mul_zero]
  have il : IntervalIntegrable f volume 0 o.A :=
    (((kernel_cont o.g (Y_meas o.g) 1).mul continuous_const).intervalIntegrable _ _).congr_uIoo
      hl.symm
  have ir : IntervalIntegrable f volume o.A 1 := intervalIntegrable_const.congr_uIoo hr.symm
  have he : response o.g α (fun _ ↦ 0) = ∫ x in (0:ℝ)..1, f x := by
    simp [response, pathValue, f]
  rw [he, ← intervalIntegral.integral_add_adjacent_intervals il ir,
    intervalIntegral.integral_congr_uIoo hl, intervalIntegral.integral_congr_uIoo hr,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_zero, add_zero]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le ha.1] at hx
  exact (survives_pending o.g ⟨hx.1, hx.2.trans ha.2⟩ le_rfl).symm

end Variation
end ProphetSeparation.WidthBarrier

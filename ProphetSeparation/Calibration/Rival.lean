module

public import ProphetSeparation.Calibration.Tangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rival survival in one label's area coordinate

Earlier times see a larger rate of activation and smaller survival.
This gives a linear upper bound for the product of all rival survivals
in the distinguished label's area coordinate.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration

open Clock Interpolation Set Finset

variable {n : ℕ} {I : Instance n} {w : Selector n}
    (s : Schedule I w (720 / 1000))

/-- Rival pressure per unit of own area. -/
def pressure (i : Fin n) (t : ℝ) : ℝ :=
  ∑ j ∈ univ.erase i, rate I s.x j t / survival I s.x j t

/-- Residual mass attributable to labels other than `i`. -/
def rivalMass (i : Fin n) (z : ℝ) : ℝ := ∑ j ∈ univ.erase i, excess s j z

theorem rate_anti (i : Fin n) : Antitone (rate I s.x i) := by
  intro u t hut
  unfold rate Law.mean
  refine sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left ?_ ((I i).mass_nonneg v hv)
  dsimp only
  split
  · next h => rw [ite_eq_left (hut.trans_lt h)]
  · split <;> norm_num

theorem pressure_nonneg (i : Fin n) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ pressure s i t :=
  sum_nonneg fun j _ ↦ div_nonneg (rate_nonneg I s.x j t) (s.survival_pos j ht).le

theorem pressure_anti (i : Fin n) : AntitoneOn (pressure s i) (Ici 0) := by
  intro u hu t _ hut
  exact sum_le_sum fun j _ ↦ div_le_div₀ (rate_nonneg I s.x j u) (rate_anti s j hut)
    (s.survival_pos j hu) (survival_mono I s.x j hut)

theorem others_deriv (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (others I s.x i) (others I s.x i t * pressure s i t) (Ici t) t := by
  have hd := HasDerivWithinAt.fun_finsetProd (u := univ.erase i)
    (fun j _ ↦ survival_deriv I s.x j t)
  simp only [smul_eq_mul] at hd
  unfold others pressure
  rw [mul_sum]
  convert hd using 1
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← prod_erase_mul _ _ hj, mul_assoc, mul_div_cancel₀ _ (s.survival_pos j ht).ne']

/-- Rival survival lies below the terminal tangent in the area coordinate. -/
theorem rival_line (i : Fin n) {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    others I s.x i u + pressure s i t * (area I s.x i t - area I s.x i u) ≤
      others I s.x i t := by
  let f (v : ℝ) := others I s.x i u + pressure s i t * (area I s.x i v - area I s.x i u)
  have hd (v : ℝ) : HasDerivAt f (pressure s i t * others I s.x i v) v :=
    (((s.area_deriv i v).sub_const _).const_mul _).const_add _
  change f t ≤ _
  refine image_le_of_deriv_right_le_deriv_boundary (a := u) (b := t)
    (fun v _ ↦ (hd v).continuousAt.continuousWithinAt)
    (fun v _ ↦ (hd v).hasDerivWithinAt) (by simp [f])
    (others_continuous I s.x i).continuousOn
    (fun v hv ↦ others_deriv s i (hu.trans hv.1)) ?_ ⟨hut, le_rfl⟩
  intro v hv
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (pressure_anti s i (hu.trans hv.1)
    (hu.trans hut) hv.2.le) (s.others_pos i (hu.trans hv.1)).le

theorem residual_split (i : Fin n) (z : ℝ) :
    residual s z = excess s i z + rivalMass s i z :=
  (add_sum_erase _ _ (mem_univ i)).symm

theorem total_split (i : Fin n) (z : ℝ) :
    ∑ j, loadAt s j z = loadAt s i z + pressure s i (timeAt s z) :=
  (add_sum_erase _ _ (mem_univ i)).symm

theorem rival_tangent (i : Fin n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rivalMass s i a - (b - a) * pressure s i (timeAt s a) ≤ rivalMass s i b := by
  unfold rivalMass pressure
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_le_sum fun j _ ↦ excess_tangent s j ha hb

theorem excess_nonneg (i : Fin n) (z : ℝ) : 0 ≤ excess s i z :=
  sum_nonneg fun v hv ↦ mul_nonneg ((I i).mass_nonneg v hv) (le_max_right _ _)

theorem excess_le (i : Fin n) {z : ℝ} (hz : 0 ≤ z) :
    excess s i z ≤ (1 - z) * rate I s.x i (timeAt s z) := by
  rw [excess_eq, Schedule.part, mul_div_assoc]
  have hu := mul_le_mul_of_nonneg_left (coord_le_own s i hz) (rate_nonneg I s.x i (timeAt s z))
  unfold own at hu
  linarith only [hu, s.bid_le_rate (timeAt s z) i]

theorem rival_bounds (i : Fin n) {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    rivalMass s i z / (1 - z) ≤ pressure s i (timeAt s z) ∧
    pressure s i (timeAt s z) ≤ (1 - residual s z - s.part (timeAt s z) i) / z := by
  constructor
  · rw [div_le_iff₀ (sub_pos.mpr hz'), mul_comm, pressure, mul_sum]
    refine sum_le_sum fun j _ ↦ (excess_le s j hz.le).trans ?_
    exact mul_le_mul_of_nonneg_left (le_div_self (rate_nonneg I s.x j _) (alive_pos s j z)
      (alive_le_one s j z)) (sub_nonneg.mpr hz'.le)
  · rw [le_div_iff₀ hz]
    have h : z * pressure s i (timeAt s z) ≤ ∑ j ∈ univ.erase i, s.part (timeAt s z) j := by
      rw [pressure, mul_sum]
      refine sum_le_sum fun j _ ↦ ?_
      have h' := mul_le_mul_of_nonneg_right (mass_le_alive_own s j hz.le) (loadAt_nonneg s j z)
      refine h'.trans_eq ?_
      unfold loadAt own Schedule.part
      have hp := alive_pos s j z
      field_simp
    rw [sum_erase_eq_sub (mem_univ i)] at h
    rw [residual_eq, s.progress_eq (by norm_num)]
    linarith only [h, s.total_bid_le_one (timeAt s z)]

/-- Every active score pays at least the present rival survival times its
remaining length. -/
theorem unpaid_ge (i : Fin n) (z : ℝ) :
    (1 - alive s i z) * others I s.x i (timeAt s z) ≤ 720 / 1000 * excess s i z := by
  let t := timeAt s z
  have ht := timeAt_nonneg s z
  unfold alive survival excess Law.mean
  rw [sub_sub_cancel, sum_mul, mul_sum]
  refine sum_le_sum fun v hv ↦ ?_
  dsimp only
  rw [mul_assoc, mul_left_comm (720 / 1000 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ ((I i).mass_nonneg v hv)
  rcases le_total (s.x i v) t with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), zero_mul]
    exact mul_nonneg (by norm_num) (le_max_right _ _)
  have ha : (s.x i v - t) * others I s.x i t ≤ area I s.x i (s.x i v) - area I s.x i t := by
    have hf := others_continuous I s.x i
    unfold area
    rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
    have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h
      (intervalIntegrable_const (c := others I s.x i t)) (hf.intervalIntegrable _ _)
      (fun _ hu ↦ s.others_mono i ht (ht.trans hu.1) hu.1)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hm
  rw [s.exactArea] at ha
  rw [max_eq_left (sub_nonneg.mpr h)]
  refine ha.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (le_max_left (choiceProb I w i v - own s i z) 0) (by norm_num)))
  dsimp only [t, own]
  ring

/-- The product of rivals' survivals is at most one less the mass they still owe. -/
theorem rival_survival (i : Fin n) (z : ℝ) :
    others I s.x i (timeAt s z) ≤ 1 - 720 / 1000 * rivalMass s i z := by
  have he := live_residual s z
  rw [s.live_eq i, residual_split s i] at he
  have h := unpaid_ge s i z
  unfold alive at h
  linarith only [he, h]

end ProphetSeparation.Calibration

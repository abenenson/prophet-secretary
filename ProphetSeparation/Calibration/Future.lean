module

public import ProphetSeparation.Calibration.Past
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A triangular deduction from future survival

For each atom individually, its own area grows at least as fast as
the common coordinate. The latter is convex in remaining time, so the
same affine envelope applies at each fraction of every active length.
This gives a common deduction without integrating a random cutoff.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration

open Clock Interpolation Set Finset

variable {n : ℕ} {I : Instance n} {w : Selector n}
    (s : Schedule I w (720 / 1000))

/-- Integral of the affine lower bound for remaining rival mass over
an initial fraction `q` of each remaining length. -/
def triangle (i : Fin n) (z U q : ℝ) : ℝ :=
  q * rivalMass s i z - q ^ 2 * pressure s i (timeAt s z) * U / 2

theorem own_growth (i : Fin n) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b - a ≤ own s i b - own s i a := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  obtain ⟨t, _, he⟩ := own_secant s i ha h
  rw [he]
  exact le_div_self (sub_nonneg.mpr hab) (alive_pos s i t) (alive_le_one s i t)

theorem end_coord (i : Fin n) (v : ℝ) {z U : ℝ} (hz : 0 ≤ z)
    (h : timeAt s z ≤ s.x i v) (hu : 1 - own s i z ≤ U) : s.coord (s.x i v) - z ≤ U := by
  have ht := (s.duration i v).1
  have hc := s.coord_strict (by norm_num)
  have he := hc.monotoneOn (timeAt_nonneg s z) ht h
  rw [coord_timeAt s hz] at he
  have ho : own s i (s.coord (s.x i v)) ≤ 1 := by
    rw [own, timeAt_coord s ht, s.exactArea, mul_div_cancel_left₀ _ (by norm_num)]
    exact (choiceProb_mem I w i v).2
  exact (own_growth s i hz he).trans ((sub_le_sub ho le_rfl).trans hu)

/-- A bound at each fraction of an atom's remaining activation window. -/
theorem future_line (i : Fin n) (v : ℝ) {z U p : ℝ} (hz : 0 ≤ z)
    (h : timeAt s z ≤ s.x i v) (hu : 1 - own s i z ≤ U) (hp : p ∈ Icc (0 : ℝ) 1) :
    others I s.x i (timeAt s z + p * (s.x i v - timeAt s z)) ≤
      1 - 720 / 1000 * (rivalMass s i z - pressure s i (timeAt s z) * U * p) := by
  let t := mix p (timeAt s z) (s.x i v)
  have ht := (timeAt_nonneg s z).trans (mix_mem hp h).1
  have h0 : 0 ≤ s.coord t := div_nonneg (s.clock_nonneg ht) (by norm_num)
  have hc : s.coord t - z ≤ p * U := by
    have hm := s.coord_mix (by norm_num) (timeAt_nonneg s z) h hp
    rw [coord_timeAt s hz, mix_eq p z] at hm
    unfold t
    linarith only [hm, mul_le_mul_of_nonneg_left (end_coord s i v hz h hu) hp.1]
  have hd := rival_survival s i (s.coord t)
  rw [timeAt_coord s ht] at hd
  rw [← mix_eq]
  refine hd.trans ?_
  linarith only [rival_tangent s i hz h0,
    mul_le_mul_of_nonneg_right hc (pressure_nonneg s i (timeAt_nonneg s z))]

private theorem affine_area (i : Fin n) {t d q A B : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q)
    (h : ∀ p ∈ Icc (0 : ℝ) q, others I s.x i (t + p * d) ≤ A + B * p) :
    area I s.x i (t + q * d) ≤ area I s.x i t + d * (A * q + B * q ^ 2 / 2) := by
  let f (p : ℝ) := area I s.x i (t + p * d)
  let g (p : ℝ) := area I s.x i t + d * (A * p + B * p ^ 2 / 2)
  have hf (p : ℝ) : HasDerivAt f (others I s.x i (t + p * d) * d) p := by
    simpa [f, Function.comp_def] using (s.area_deriv i (t + p * d)).comp p
      (((hasDerivAt_id' p).mul_const d).const_add t)
  have hg (p : ℝ) : HasDerivAt g ((A + B * p) * d) p := by
    have hid := hasDerivAt_id' p
    convert (((hid.const_mul A).add (((hid.pow 2).const_mul B).div_const 2)).const_mul
      d).const_add (area I s.x i t) using 1
    ring
  exact image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := q)
    (fun p _ ↦ (hf p).continuousAt.continuousWithinAt)
    (fun p _ ↦ (hf p).hasDerivWithinAt) (show f 0 ≤ g 0 by simp [f, g])
    (fun p _ ↦ (hg p).continuousAt.continuousWithinAt)
    (fun p _ ↦ (hg p).hasDerivWithinAt)
    (fun p hp ↦ mul_le_mul_of_nonneg_right (h p ⟨hp.1, hp.2.le⟩) hd) ⟨hq, le_rfl⟩

theorem future_atom (i : Fin n) (v : ℝ) {z U q : ℝ} (hz : 0 ≤ z)
    (hu : 1 - own s i z ≤ U) (hq : q ∈ Icc (0 : ℝ) 1) :
    720 / 1000 * max (choiceProb I w i v - own s i z) 0 ≤
      max (s.x i v - timeAt s z) 0 * (1 - 720 / 1000 * triangle s i z U q) := by
  by_cases h : timeAt s z < s.x i v
  · have h0 := (active_iff s i v z).mp h
    rw [max_eq_left (sub_nonneg.mpr h0.le), max_eq_left (sub_nonneg.mpr h.le)]
    have ha := affine_area s i (t := timeAt s z)
      (A := 1 - 720 / 1000 * rivalMass s i z)
      (B := 720 / 1000 * pressure s i (timeAt s z) * U)
      (sub_nonneg.mpr h.le) hq.1 (fun p hp ↦ by
        linarith only [future_line s i v hz h.le hu ⟨hp.1, hp.2.trans hq.2⟩])
    have hm := mix_mem hq h.le
    rw [mix_eq] at hm
    have hb := (s.area_sub_le i ((timeAt_nonneg s z).trans hm.1) hm.2).trans
      (mul_le_of_le_one_right (sub_nonneg.mpr hm.2) (s.others_le_one i (s.duration i v).1))
    rw [s.exactArea] at hb
    unfold own triangle
    linarith only [ha, hb]
  · have h0 := le_of_not_gt (mt (active_iff s i v z).mpr h)
    rw [max_eq_right (sub_nonpos.mpr h0), max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
    simp

/-- Average the atomwise deduction at the common fraction `q`. -/
theorem future_survival (i : Fin n) {z U q : ℝ} (hz : 0 ≤ z)
    (hu : 1 - own s i z ≤ U) (hq : q ∈ Icc (0 : ℝ) 1) :
    720 / 1000 * excess s i z ≤
      (1 - alive s i z) * (1 - 720 / 1000 * triangle s i z U q) := by
  unfold excess alive survival Law.mean
  rw [sub_sub_cancel, mul_sum, sum_mul]
  refine sum_le_sum fun v hv ↦ ?_
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (future_atom s i v hz hu hq) ((I i).mass_nonneg v hv)

end ProphetSeparation.Calibration

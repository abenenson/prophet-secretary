module

public import ProphetSeparation.Calibration.Arc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison and continuity for constant initial mass

At a fixed score, raising the initial survival increases its value
at the crossing by at least the same amount. Continuity follows
by bracketing the crossing between two fixed mass coordinates.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Drift

open Set

open intervalIntegral

variable (D : Drift) {p a w L z : ℝ}

open Filter
open scoped Topology

/-- Survival at the score crossing. -/
def terminal (p a w : ℝ) := D.level p a (D.meet p a w)

/-- Integral of a weighted reciprocal power along the initial arc. -/
def power (p a : ℝ) (f : ℝ → ℝ) (m : ℕ) (L : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..L, f t * ((D.level p a t)⁻¹) ^ m

variable {X : Type*} {l : Filter X} {P A W : X → ℝ}

theorem tendsto_power (hp : 0 ≤ p) (ha : 0 < a)
    (hP : Tendsto P l (𝓝 p)) (hA : Tendsto A l (𝓝 a)) (hW : Tendsto W l (𝓝 L))
    (hP' : ∀ᶠ i in l, 0 ≤ P i) {f : ℝ → ℝ} (hf : Continuous f) (m : ℕ) :
    Tendsto (fun i ↦ D.power (P i) (A i) f m (W i)) l (𝓝 (D.power p a f m L)) := by
  let F (q : ℝ × ℝ) (z : ℝ) :=
    f z * ((D.level (max q.1 0) (max q.2 (a/2)) z)⁻¹) ^ m
  have hF : Continuous (Function.uncurry F) := by
    apply Continuous.mul (hf.comp continuous_snd)
    apply Continuous.pow
    apply Continuous.inv₀
    · have := D.T_cont
      unfold level
      fun_prop
    intro q
    exact (D.level_pos (le_max_right _ _) (lt_max_of_lt_right (half_pos ha)) _).ne'
  have h := continuous_parametric_primitive_of_continuous
    (μ := MeasureTheory.volume) (a₀ := 0) (f := F) hF
  have ht := (h.tendsto ((p, a), L)).comp ((hP.prodMk_nhds hA).prodMk_nhds hW)
  simp only [F, Function.comp_def, max_eq_left hp, max_eq_left (half_le_self ha.le)] at ht
  apply ht.congr'
  filter_upwards [hP', hA.eventually (lt_mem_nhds (half_lt_self ha))] with i hi hi'
  simp only [power, max_eq_left hi, max_eq_left (le_of_lt hi')]

theorem tendsto_run (hp : 0 ≤ p) (ha : 0 < a)
    (hP : Tendsto P l (𝓝 p)) (hA : Tendsto A l (𝓝 a)) (hW : Tendsto W l (𝓝 L))
    (hP' : ∀ᶠ i in l, 0 ≤ P i) :
    Tendsto (fun i ↦ D.run (P i) (A i) (W i)) l (𝓝 (D.run p a L)) := by
  simpa only [power, run, pow_one, one_mul] using
    D.tendsto_power hp ha hP hA hW hP' (continuous_const (y := (1 : ℝ))) 1

theorem tendsto_meet (hp : 0 ≤ p) (ha : 0 < a)
    (hP : Tendsto P l (𝓝 p)) (hA : Tendsto A l (𝓝 a)) (hW : Tendsto W l (𝓝 w))
    (hP' : ∀ᶠ i in l, 0 ≤ P i) :
    Tendsto (fun i ↦ D.meet (P i) (A i) (W i)) l (𝓝 (D.meet p a w)) := by
  have ht (z : ℝ) := D.tendsto_run hp ha hP hA (tendsto_const_nhds (x := z)) hP'
  have hA' := hA.eventually (lt_mem_nhds ha)
  refine tendsto_order.mpr ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hb := D.run_strict hp ha hx
    rw [D.run_meet hp ha] at hb
    filter_upwards [hP', hA', Tendsto.eventually_lt (ht x) hW hb]
      with i hi hi' h
    apply (D.run_strict hi hi').lt_iff_lt.mp
    rwa [D.run_meet hi hi']
  · have hb := D.run_strict hp ha hy
    rw [D.run_meet hp ha] at hb
    filter_upwards [hP', hA', Tendsto.eventually_lt hW (ht y) hb]
      with i hi hi' h
    apply (D.run_strict hi hi').lt_iff_lt.mp
    rwa [D.run_meet hi hi']

theorem tendsto_terminal (hp : 0 ≤ p) (ha : 0 < a)
    (hP : Tendsto P l (𝓝 p)) (hA : Tendsto A l (𝓝 a)) (hW : Tendsto W l (𝓝 w))
    (hP' : ∀ᶠ i in l, 0 ≤ P i) :
    Tendsto (fun i ↦ D.terminal (P i) (A i) (W i)) l (𝓝 (D.terminal p a w)) :=
  hA.add (hP.mul ((D.T_cont.tendsto _).comp (D.tendsto_meet hp ha hP hA hW hP')))

theorem meet_mono {q b : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (hpq : p ≤ q) (hab : a ≤ b)
    (hw : 0 ≤ w) : D.meet p a w ≤ D.meet q b w := by
  have hq := hp.trans hpq
  have hb := ha.trans_le hab
  apply (D.run_strict hq hb).le_iff_le.mp
  rw [D.run_meet hq hb]
  refine le_trans ?_ (D.run_meet hp ha w).le
  refine integral_mono_on (D.meet_nonneg hp ha hw) ((D.inv_cont hq hb).intervalIntegrable _ _)
    ((D.inv_cont hp ha).intervalIntegrable _ _) ?_
  intro t _
  exact inv_anti₀ (D.level_pos hp ha t)
    (add_le_add hab (mul_le_mul_of_nonneg_right hpq (D.T_nonneg t)))

theorem terminal_mono {q b : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (hpq : p ≤ q) (hab : a ≤ b)
    (hw : 0 ≤ w) : D.terminal p a w ≤ D.terminal q b w :=
  add_le_add hab (mul_le_mul hpq (D.T_mono (D.meet_mono hp ha hpq hab hw)) (D.T_nonneg _)
    (hp.trans hpq))

theorem terminal_strict (hp : 0 ≤ p) (hw : 0 ≤ w) :
    StrictMonoOn (fun a ↦ D.terminal p a w) (Ioi 0) := by
  intro a ha b _ hab
  exact add_lt_add_of_lt_of_le hab (mul_le_mul_of_nonneg_left
    (D.T_mono (D.meet_mono hp ha le_rfl hab.le hw)) hp)

theorem terminal_lower (hp : 0 ≤ p) (a w : ℝ) : a ≤ D.terminal p a w :=
  le_add_of_nonneg_right (mul_nonneg hp (D.T_nonneg _))

theorem terminal_upper (hp : 0 ≤ p) (ha : 0 < a) (hw : 0 ≤ w) :
    D.terminal p a w ≤ Real.exp ((1 + 3 * p) * w) * a := by
  have hz := D.meet_nonneg hp ha hw
  have h := D.log_le hp ha hz
  rw [D.run_meet hp ha, div_le_iff₀ (by positivity), sub_le_iff_le_add, mul_comm w] at h
  have ht := Real.exp_le_exp_of_le h
  rw [Real.exp_log (by positivity), Real.exp_add, Real.exp_log ha] at ht
  refine le_trans ?_ ht
  unfold terminal level
  linarith only [hz, mul_nonneg hp hz, mul_le_mul_of_nonneg_left (D.T_le hz) hp]

theorem terminal_reaches {r : ℝ} (hp : 0 ≤ p) (hw : 0 ≤ w) (hr : 0 < r) :
    ∃ a, 0 < a ∧ D.terminal p a w = r := by
  let a := r / Real.exp ((1 + 3 * p) * w)
  have ha : 0 < a := by unfold a; positivity
  have he := Real.exp_pos ((1 + 3 * p) * w)
  have hab : a ≤ r := div_le_self hr.le (Real.one_le_exp (by positivity))
  have hl := D.terminal_upper hp ha hw
  rw [show Real.exp ((1 + 3 * p) * w) * a = r from mul_div_cancel₀ _ he.ne'] at hl
  have hc : ContinuousOn (fun b ↦ D.terminal p b w) (Icc a r) := by
    intro b hb
    exact D.tendsto_terminal hp (ha.trans_le hb.1) tendsto_const_nhds
      continuousWithinAt_id tendsto_const_nhds (Eventually.of_forall fun _ ↦ hp)
  obtain ⟨b, hb, ht⟩ := intermediate_value_Icc hab hc ⟨hl, D.terminal_lower hp r w⟩
  exact ⟨b, ha.trans_le hb.1, ht⟩

/-- Initial survival which gives the requested terminal value at score w. -/
def start (p r w : ℝ) := Classical.epsilon (fun a ↦ 0 < a ∧ D.terminal p a w = r)

variable {r : ℝ}

theorem start_pos (hp : 0 ≤ p) (hr : 0 < r) (hw : 0 ≤ w) : 0 < D.start p r w :=
  (Classical.epsilon_spec (D.terminal_reaches hp hw hr)).1

theorem terminal_start (hp : 0 ≤ p) (hr : 0 < r) (hw : 0 ≤ w) :
    D.terminal p (D.start p r w) w = r :=
  (Classical.epsilon_spec (D.terminal_reaches hp hw hr)).2

theorem start_le_iff (hp : 0 ≤ p) (hr : 0 < r) (hw : 0 ≤ w) (ha : 0 < a) :
    D.start p r w ≤ a ↔ r ≤ D.terminal p a w := by
  rw [← (D.terminal_strict hp hw).le_iff_le (D.start_pos hp hr hw) ha, D.terminal_start hp hr hw]

theorem le_start_iff (hp : 0 ≤ p) (hr : 0 < r) (hw : 0 ≤ w) (ha : 0 < a) :
    a ≤ D.start p r w ↔ D.terminal p a w ≤ r := by
  rw [← (D.terminal_strict hp hw).le_iff_le ha (D.start_pos hp hr hw), D.terminal_start hp hr hw]

theorem start_anti (hr : 0 < r) (hw : 0 ≤ w) :
    AntitoneOn (fun p ↦ D.start p r w) (Ici 0) := by
  intro p hp q hq hpq
  rw [D.start_le_iff hq hr hw (D.start_pos hp hr hw)]
  exact (D.terminal_start hp hr hw).symm.trans_le
    (D.terminal_mono hp (D.start_pos hp hr hw) hpq le_rfl hw)

theorem tendsto_start {R : X → ℝ} (hp : 0 ≤ p) (hr : 0 < r) (hw : 0 ≤ w)
    (hP : Tendsto P l (𝓝 p)) (hR : Tendsto R l (𝓝 r)) (hW : Tendsto W l (𝓝 w))
    (hP' : ∀ᶠ i in l, 0 ≤ P i) (hW' : ∀ᶠ i in l, 0 ≤ W i) :
    Tendsto (fun i ↦ D.start (P i) (R i) (W i)) l (𝓝 (D.start p r w)) := by
  have ht (a : ℝ) (ha : 0 < a) := D.tendsto_terminal hp ha hP tendsto_const_nhds hW hP'
  have hR' := hR.eventually (lt_mem_nhds hr)
  refine tendsto_order.mpr ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rcases le_or_gt x 0 with h | h
    · filter_upwards [hP', hR', hW'] with i hi hr' hw' using h.trans_lt (D.start_pos hi hr' hw')
    have hb := lt_of_not_ge (mt (D.start_le_iff hp hr hw h).mpr hx.not_ge)
    filter_upwards [hP', hR', hW', (ht x h).eventually_lt hR hb] with i hi hr' hw' hu
    exact lt_of_not_ge (mt (D.start_le_iff hi hr' hw' h).mp hu.not_ge)
  · have h := (D.start_pos hp hr hw).trans hy
    have hb := lt_of_not_ge (mt (D.le_start_iff hp hr hw h).mpr hy.not_ge)
    filter_upwards [hP', hR', hW', hR.eventually_lt (ht y h) hb] with i hi hr' hw' hu
    exact lt_of_not_ge (mt (D.le_start_iff hi hr' hw' h).mp hu.not_ge)

end ProphetSeparation.Calibration.Drift

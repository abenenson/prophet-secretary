module

public import ProphetSeparation.WidthBarrier.Existence.Response
public import ProphetSeparation.WidthBarrier.Existence.Slopes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directional response of the running value

The limit `Move.online_lim` gives the first variation of the online value.
The lower slope bounds make the times of hits on any atomic price negligible.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open Real MeasureTheory Set Filter Topology
namespace Variation

variable {g : RunningGame} {f : ℝ → ℝ}

lemma slope_strict {l : ℝ} (hl : 0 < l) (hs : lowerSlope f l) :
    StrictMonoOn f (Icc 0 1) := by
  intro u hu v hv h
  exact sub_pos.mp ((mul_pos hl (sub_pos.mpr h)).trans_le (hs u v hu.1 h.le hv.2))

lemma strictX (hd : 0 < g.d) : StrictMonoOn g.X (Icc 0 1) :=
  slope_strict (commonSlope_pos g hd) (lowerSlopes g).1

lemma strictY (hd : 0 < g.d) : StrictMonoOn g.Y (Icc 0 1) :=
  slope_strict (commonSlope_pos g hd) (lowerSlopes g).2

/-- Integrated forcing weighted by survival from horizon `u` to the time of the forcing. -/
def pathValue (g : RunningGame) (f q : ℝ → ℝ) (u : ℝ) :=
  ∫ t in (0:ℝ)..u, pathSurvival g f t u * q t

lemma path_limit (g : RunningGame) (hf : Measurable f) {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) {r : ℕ → ℝ → ℝ} {q : ℝ → ℝ}
    (hm : ∀ n, Measurable (r n)) (C : ℝ)
    (hb : ∀ n t, t ∈ Icc (0:ℝ) 1 → |r n t| ≤ C)
    (hl : ∀ᵐ t ∂volume, t ∈ Icc (0:ℝ) 1 → Tendsto (fun n ↦ r n t) atTop (𝓝 (q t))) :
    Tendsto (fun n ↦ pathValue g f (r n) u) atTop (𝓝 (pathValue g f q u)) := by
  have hs : uIoc 0 u ⊆ Icc (0:ℝ) 1 := by
    rw [uIoc_of_le hu.1]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hu.2)
  unfold pathValue
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    (.of_forall fun n ↦ ((kernel_cont g hf u).measurable.mul (hm n)).aestronglyMeasurable)
    (.of_forall fun n ↦ ae_of_all _ fun t ht ↦ ?_) intervalIntegrable_const ?_
  · have ht' : t ≤ u := (show t ∈ Ioc 0 u by rwa [uIoc_of_le hu.1] at ht).2
    have hk := kernel_bounds g f ht'
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hk.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hk.2).trans (hb n t (hs ht))
  filter_upwards [hl] with t h
  exact fun ht ↦ (h (hs ht)).const_mul _

namespace Move
variable (m : Move g)

lemma corr_meas (n : ℕ) {x y : ℝ → ℝ} (hx : Measurable x) (hy : Measurable y) :
    Measurable fun t ↦ m.corr n (y t) (x t) :=
  ((((gain_continuous _).measurable.comp hy).sub ((gain_continuous g).measurable.comp hx)).add
    ((hazard_meas g hx).mul (hy.sub hx))).div_const _

lemma alone_eq (n : ℕ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    ((m.game n).X u - g.X u) / m.step n =
      pathValue g g.X (fun t ↦ m.corr n ((m.game n).X t) (g.X t)) u := by
  let f := m.game n
  let dz := fun t ↦ (streamGain f (f.X t) - streamGain g (g.X t)) / m.step n
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun r ↦ (f.X r - g.X r) / m.step n) (dz t) (Icc 0 1) t :=
    ((X_gain_deriv f ht).sub (X_gain_deriv g ht)).div_const _
  have hc : ContinuousOn dz (Icc 0 1) :=
    (((gain_continuous f).comp_continuousOn f.alone_equation.2).sub
      ((gain_continuous g).comp_continuousOn g.alone_equation.2)).div_const _
  rw [← kernel_integral g (X_meas g) g.alone_equation.2 g.X_mono
    (show (f.X 0 - g.X 0) / m.step n = 0 by simp [f.X_zero, g.X_zero]) hd hc hu]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [corr, hazard, dz, f]
  ring

/-- First variation along the path with no sure offer remaining. -/
theorem alone_lim (hd : 0 < g.d) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n ↦ ((m.game n).X u - g.X u) / m.step n) atTop
      (𝓝 (pathValue g g.X (fun t ↦ m.q (g.X t)) u)) := by
  simp_rw [fun n ↦ m.alone_eq n hu]
  refine path_limit g (X_meas g) hu (fun n ↦ m.corr_meas n (X_meas g) (X_meas _))
    (m.C + 4*g.rate*m.C) (fun n t ht ↦ m.corr_bound n ((m.game n).X_bounds ht).1
      (m.distance n ht).1) ?_
  filter_upwards [ae_no_atom g (strictX hd).injOn] with t ht
  intro h
  exact m.corr_lim (fun n ↦ ((m.game n).X_bounds h).1) (fun n ↦ (m.distance n h).1) (ht h)

/-- Difference quotient of the better of the sure price and the continuation value. -/
def priceChange (n : ℕ) (t : ℝ) :=
  (max (m.game n).a ((m.game n).X t) - max g.a (g.X t)) / m.step n

lemma priceChange_bound (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |m.priceChange n t| ≤ 2*m.C := by
  rw [priceChange, abs_div, abs_of_pos (m.pos n), div_le_iff₀ (m.pos n),
    mul_comm (2*m.C)]
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  refine max_le ?_ (m.distance n ht).1
  rw [m.price, add_sub_cancel_left, abs_mul, abs_of_pos (m.pos n)]
  exact mul_le_mul_of_nonneg_left (by linarith [m.nonneg, m.size]) (m.pos n).le

lemma priceChange_lim (hd : 0 < g.d) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hne : g.X t ≠ g.a) :
    Tendsto (fun n ↦ m.priceChange n t) atTop (𝓝 (if g.X t < g.a then m.a
      else pathValue g g.X (fun r ↦ m.q (g.X r)) t)) := by
  have ha : Tendsto (fun n ↦ (m.game n).a) atTop (𝓝 g.a) := by
    simp_rw [m.price]
    simpa using (m.small.mul_const m.a).const_add g.a
  have hx := m.near (y := fun n ↦ (m.game n).X t) (fun n ↦ (m.distance n ht).1)
  rcases hne.lt_or_gt with h|h
  · rw [ite_eq_left h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx.eventually_lt ha h] with n hn
    rw [priceChange, max_eq_left h.le, max_eq_left (le_of_lt hn), m.price, add_sub_cancel_left,
      mul_div_cancel_left₀ _ (m.pos n).ne']
  · rw [ite_eq_right (not_lt_of_ge h.le)]
    refine (m.alone_lim hd ht).congr' ?_
    filter_upwards [ha.eventually_lt hx h] with n hn
    rw [priceChange, max_eq_right h.le, max_eq_right (le_of_lt hn)]

/-- Forcing in the variation of the time-weighted pending value. -/
def pendingChange (n : ℕ) (t : ℝ) :=
  m.priceChange n t + t * m.corr n ((m.game n).Y t) (g.Y t)

lemma pendingChange_meas (n : ℕ) : Measurable (m.pendingChange n) := by
  have hp : Measurable (m.priceChange n) :=
    (((measurable_const.max (X_meas _)).sub (measurable_const.max (X_meas g)))).div_const _
  exact hp.add (measurable_id'.mul (m.corr_meas n (Y_meas g) (Y_meas _)))

lemma pendingChange_bound (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |m.pendingChange n t| ≤ 2*m.C + (m.C + 4*g.rate*m.C) := by
  apply (abs_add_le _ _).trans
  refine add_le_add (m.priceChange_bound n ht) ?_
  rw [abs_mul, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans
    (m.corr_bound n ((m.game n).Y_bounds ht).1 (m.distance n ht).2)

lemma pending_eq (n : ℕ) :
    ((m.game n).online - g.online) / m.step n = pathValue g g.Y (m.pendingChange n) 1 := by
  let f := m.game n
  let flow (j : RunningGame) (t : ℝ) := max j.a (j.X t) + t * streamGain j (j.Y t)
  let dz := fun t ↦ (flow f t - flow g t) / m.step n
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun r ↦ (f.weighted r - g.weighted r) / m.step n)
        (dz t) (Icc 0 1) t :=
    ((weighted_gain_deriv f ht).sub (weighted_gain_deriv g ht)).div_const _
  have hc (j : RunningGame) : ContinuousOn (flow j) (Icc 0 1) :=
    (continuousOn_const.sup j.alone_equation.2).add
      (continuousOn_id.mul ((gain_continuous j).comp_continuousOn j.Y_continuous))
  have hdz : ContinuousOn dz (Icc 0 1) := ((hc f).sub (hc g)).div_const _
  have ho (j : RunningGame) : j.online = j.weighted 1 := by
    rw [weighted_all j (right_mem_Icc.mpr zero_le_one), mul_one]
    rfl
  rw [ho, ho, ← kernel_integral g (Y_meas g) g.Y_continuous g.Y_mono
    (show (f.weighted 0 - g.weighted 0) / m.step n = 0 by
      simp [f.weighted_zero, g.weighted_zero]) hd hdz (right_mem_Icc.mpr zero_le_one)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  dsimp only [pendingChange, priceChange, corr, hazard, dz, f, flow]
  rw [weighted_all _ ht, weighted_all _ ht]
  ring

end Move

/-- First variation in the three parameters, with direction α for the sure price
and forcing q for the gain at a fixed threshold. -/
def response (g : RunningGame) (α : ℝ) (q : ℝ → ℝ) :=
  pathValue g g.Y (fun t ↦ (if g.X t < g.a then α
    else pathValue g g.X (fun r ↦ q (g.X r)) t) + t * q (g.Y t)) 1

/-- The online quotient converges for every admissible direction at positive drift. -/
theorem Move.online_lim (m : Move g) (hd : 0 < g.d) :
    Tendsto (fun n ↦ ((m.game n).online - g.online) / m.step n) atTop
      (𝓝 (response g m.a m.q)) := by
  simp_rw [m.pending_eq]
  refine path_limit g (Y_meas g) (right_mem_Icc.mpr zero_le_one) m.pendingChange_meas _
    (fun n _ ht ↦ m.pendingChange_bound n ht) ?_
  filter_upwards [ae_no_atom g (strictY hd).injOn, ae_no_tie (strictX hd).injOn g.a]
    with t hy hx
  intro ht
  exact (m.priceChange_lim hd ht (hx ht)).add
    ((m.corr_lim (y := fun n ↦ (m.game n).Y t) (fun n ↦ ((m.game n).Y_bounds ht).1)
      (fun n ↦ (m.distance n ht).2) (hy ht)).const_mul t)

end Variation
end ProphetSeparation.WidthBarrier

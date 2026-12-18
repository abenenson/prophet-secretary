module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import RunningComparison.Gain
public import ProphetSeparation.WidthBarrier.Flow
import ProphetSeparation.WidthBarrier.Existence.Gain
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convergence of online values on the slot grid

Under `FiniteIdentities`, `online_limit` compares the finite Bellman iterates
with the running equations. It uses no limiting pair or infimum comparison.
With `j` random offers left, the solo value uses time `j/m`. The pending value
uses `(j+1)/m`, counting the sure offer as well. The final update is handled
separately so that both curves are evaluated only on the unit interval.
-/

@[expose] public noncomputable section
namespace RunningComparison
open Set Filter
open scoped Topology
open ProphetSeparation (RunningGame)
open ProphetSeparation.WidthBarrier (streamGain X_gain_deriv gain_continuous weighted_all
  gain_response)

private def time (m j : ℕ) : ℝ := j / (m : ℝ)

private theorem time_mem {m j : ℕ} (hm : 1 ≤ m) (hj : j ≤ m) :
    time m j ∈ Icc (0 : ℝ) 1 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  exact ⟨div_nonneg (Nat.cast_nonneg _) hm'.le, (div_le_one hm').mpr (by exact_mod_cast hj)⟩

private def Accurate (f r : ℝ → ℝ) (m : ℕ) (ε : ℝ) : Prop :=
  ∀ j : ℕ, j < m → |m * (f (time m (j + 1)) - f (time m j)) - r (time m j)| ≤ ε

private theorem slopes {f r : ℝ → ℝ} (hr : ContinuousOn r (Icc 0 1))
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (r x) (Icc 0 1) x)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ m in atTop, Accurate f r m ε := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hr) ε he
  filter_upwards [eventually_ge_atTop 1, tendsto_one_div_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hδ)] with m hm hmesh
  intro j hj
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have ha := time_mem hm hj.le
  have hb := time_mem hm hj
  have eq : time m (j + 1) - time m j = 1 / m := by
    simp only [time, Nat.cast_add, Nat.cast_one]
    ring
  have hlt : time m j < time m (j + 1) := sub_pos.mp (eq.symm ▸ one_div_pos.mpr hm')
  have sub : Icc (time m j) (time m (j + 1)) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
  have hf : ContinuousOn f (Icc 0 1) := fun x hx ↦ (hd x hx).continuousWithinAt
  obtain ⟨z, hz, hval⟩ := exists_hasDerivAt_eq_slope f r hlt (hf.mono sub)
    fun x hx ↦ (hd x (sub (Ioo_subset_Icc_self hx))).hasDerivAt
      (Icc_mem_nhds (ha.1.trans_lt hx.1) (hx.2.trans_le hb.2))
  rw [eq, one_div, div_inv_eq_mul, mul_comm] at hval
  rw [← hval, ← Real.dist_eq]
  apply (hu z (sub (Ioo_subset_Icc_self hz)) _ ha _).le
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
  exact (sub_lt_sub_right hz.2 _).trans (eq.trans_lt hmesh)

variable (M : FiniteIdentities)

private def cap (g : RunningGame) := g.a + 2 * (g.d + g.firstMoment)

private structure Mesh (g : RunningGame) (m : ℕ) (ε : ℝ) : Prop where
  pos : 1 ≤ m
  tol : 0 < ε
  gain : ∀ z ∈ Icc 0 (cap g), |slotGain M g m z - streamGain g z| ≤ ε
  solo : Accurate g.X (fun t ↦ streamGain g (g.X t)) m ε
  pending : Accurate g.weighted g.pendingGrowth m ε

private theorem mesh_eventually (g : RunningGame) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, Mesh M g m ε := by
  have hlim : Tendsto (fun m : ℕ ↦ g.d * cap g / height m +
      (g.rate + g.d) * (g.d + g.firstMoment) / (2 * (m : ℝ))) atTop (𝓝 0) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := g.d * cap g)).div_atTop M.height_limit).add
        ((tendsto_const_nhds (x := (g.rate + g.d) * (g.d + g.firstMoment))).div_atTop
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
  have hx := slopes ((gain_continuous g).comp_continuousOn g.alone_equation.2)
    (fun _ ht ↦ X_gain_deriv g ht) he
  have hw := slopes g.pendingGrowth_continuous (fun _ ht ↦ g.weighted_growth ht) he
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds he), hx, hw]
    with m hm hρ hX hW
  refine ⟨hm, he, ?_, hX, hW⟩
  intro z hz
  have hb := gain_error M g hm hz
  rw [abs_sub_comm, abs_of_nonneg hb.1]
  exact hb.2.trans hρ.le

variable {g : RunningGame} {m : ℕ} {ε : ℝ}

-- Use the gain approximation only at the exact trajectory. The discrete update
-- is nonexpansive, so the incoming error is carried forward with coefficient one.
private theorem step_bound (h : Mesh M g m ε) {k : ℕ} (hk : k ≤ m)
    {z : ℝ} (hz : z ∈ Icc 0 (cap g)) (v : ℝ) :
    |k * step (slot M g m) v - (k * z + time m k * streamGain g z)| ≤
      |k * v - k * z| + ε := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast h.pos
  have ht := time_mem h.pos hk
  refine (abs_sub_le _ (k * step (slot M g m) z) _).trans (add_le_add ?_ ?_)
  · rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (step_nonexpansive M (slot_offer M g h.pos) v z)
      (Nat.cast_nonneg _)
  · have he : k * step (slot M g m) z - (k * z + time m k * streamGain g z) =
        time m k * (slotGain M g m z - streamGain g z) := by
      unfold time slotGain
      field_simp
      ring
    rw [he, abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (h.gain z hz)

private theorem solo_bound (h : Mesh M g m ε) {j : ℕ} (hj : j ≤ m) :
    |m * M.V (slot M g m) j - m * g.X (time m j)| ≤ j * (2 * ε) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast h.pos
  induction j with
  | zero => simp [time, M.V_zero, g.X_zero]
  | succ j ih =>
    have ht := time_mem h.pos (Nat.le_of_succ_le hj)
    have hz : g.X (time m j) ∈ Icc 0 (cap g) := by
      refine ⟨(g.X_bounds ht).1, (g.X_bounds ht).2.trans ?_⟩
      have hb := add_nonneg g.drift g.firstMoment_nonneg
      unfold cap
      linarith [mul_le_of_le_one_right hb ht.2, g.price]
    have hs := step_bound M h (le_refl m) hz (M.V (slot M g m) j)
    rw [show time m m = 1 from div_self hm.ne', one_mul] at hs
    have hr := h.solo j hj
    rw [M.V_succ, Nat.cast_succ]
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hs, abs_le.mp hr, ih (Nat.le_of_succ_le hj)]

private theorem max_bound (h : Mesh M g m ε) {j : ℕ} (hj : j ≤ m) :
    |max g.a (M.V (slot M g m) j) - max g.a (g.X (time m j))| ≤ 2 * ε := by
  rw [max_comm g.a, max_comm g.a]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  have hm : 0 < (m : ℝ) := by exact_mod_cast h.pos
  have hs := solo_bound M h hj
  rw [← mul_sub, abs_mul, abs_of_pos hm] at hs
  exact le_of_mul_le_mul_left (hs.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by linarith [h.tol]))) hm

private theorem scaled_weight (h : Mesh M g m ε) {j : ℕ} (hj : j ≤ m) :
    m * g.weighted (time m j) = j * g.Y (time m j) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast h.pos
  rw [weighted_all g (time_mem h.pos hj), mul_left_comm, time,
    mul_div_cancel₀ _ hm.ne', mul_comm]

private theorem pending_step (g : RunningGame) (m j : ℕ) :
    ((j : ℝ) + 2) * M.U (slot M g m) g.a (j + 1) =
      (j + 1 : ℝ) * step (slot M g m) (M.U (slot M g m) g.a j) +
        max g.a (M.V (slot M g m) (j + 1)) := by
  rw [M.U_succ, mul_div_cancel₀ _ (by positivity)]

-- The time multiplier clears the denominator of the pending recursion.
private theorem pending_bound (h : Mesh M g m ε) {j : ℕ} (hj : j + 1 ≤ m) :
    |((j : ℝ) + 1) * M.U (slot M g m) g.a j -
      m * g.weighted (time m (j + 1))| ≤ (j + 1 : ℝ) * (4 * ε) := by
  induction j with
  | zero =>
    have hr := h.pending 0 hj
    simp only [time, Nat.cast_zero, zero_div, g.weighted_zero, sub_zero,
      RunningGame.pendingGrowth, g.X_zero, max_eq_left g.price, zero_mul, add_zero] at hr
    rw [M.U_zero, Nat.cast_zero, zero_add, one_mul, one_mul, abs_sub_comm]
    exact hr.trans (by linarith [h.tol])
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    have hs := step_bound M h hj' (g.Y_bounds (time_mem h.pos hj')) (M.U (slot M g m) g.a j)
    rw [← scaled_weight M h hj', Nat.cast_succ] at hs
    have hs' := hs.trans (add_le_add (ih hj') le_rfl)
    have hr := h.pending (j + 1) hj
    rw [RunningGame.pendingGrowth, RunningGame.growth, ← gain_response] at hr
    have hx := max_bound M h hj'
    rw [Nat.cast_succ, add_assoc, one_add_one_eq_two, pending_step M]
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hs', abs_le.mp hx, abs_le.mp hr]

-- At the last update compare directly with Y(1). Its discrepancy from the
-- endpoint derivative is fixed and is absorbed by m times the tolerance.
private theorem last_bound (h : Mesh M g m ε)
    (hend : |g.pendingGrowth 1 - g.Y 1| ≤ m * ε) :
    |M.U (slot M g m) g.a m - g.Y 1| ≤ 5 * ε := by
  cases m with
  | zero => exact (Nat.not_succ_le_zero 0 h.pos).elim
  | succ j =>
    have hm : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
    have ht : time (j + 1) (j + 1) = 1 := div_self hm.ne'
    have hp := pending_bound M h (le_refl (j + 1))
    have hs := step_bound M h (le_refl (j + 1))
      (g.Y_bounds (time_mem h.pos (le_refl (j + 1)))) (M.U (slot M g (j + 1)) g.a j)
    rw [← scaled_weight M h (le_refl (j + 1)), Nat.cast_succ] at hs
    rw [Nat.cast_succ] at hp
    have hs' := hs.trans (add_le_add hp le_rfl)
    rw [ht, one_mul, g.weighted_eq zero_lt_one, mul_one] at hs'
    have hx := max_bound M h (le_refl (j + 1))
    rw [ht] at hx
    rw [RunningGame.pendingGrowth, RunningGame.growth, ← gain_response, one_mul,
      Nat.cast_succ] at hend
    have hpos : 0 < (j : ℝ) + 2 := by positivity
    apply le_of_mul_le_mul_left _ hpos
    rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, mul_sub, pending_step M]
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hs', abs_le.mp hx, abs_le.mp hend, h.tol]

/-- For every model satisfying `FiniteIdentities` and every running game, the finite
online values converge to the first-event value, even when the benchmark vanishes. -/
theorem online_limit (g : RunningGame) :
    Tendsto (fun m ↦ M.secretary (finiteGame M g m)) atTop (𝓝 g.online) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hε : 0 < ε / 6 := by positivity
  have ht : Tendsto (fun m : ℕ ↦ (m : ℝ) * (ε / 6)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hε
  filter_upwards [mesh_eventually M g hε, ht.eventually
    (eventually_ge_atTop |g.pendingGrowth 1 - g.Y 1|)] with m h hend
  rw [Real.dist_eq, (finite_values M g h.pos).1, RunningGame.online]
  exact (last_bound M h hend).trans_lt (by linarith)

end RunningComparison

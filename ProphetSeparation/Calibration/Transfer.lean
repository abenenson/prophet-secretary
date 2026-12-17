module

public import ProphetSeparation.Calibration.Path
public import ProphetSeparation.Calibration.Priority
public import ProphetSeparation.Date.Windows
public import ProphetSeparation.Dyadic
import Mathlib.Tactic.Ring

/-!
# Transfer from a calibrated clock to first-eligible guarantees

A single fixed selector suffices. The clock hypothesis here ranges over
the schedules of that selector only. The kernel-checked certificate
uses a 64 × 64 grid and 128 deficit columns.
-/

public noncomputable section

namespace ProphetSeparation.Calibration

open Finset

/-- Exact time bound needed for the fixed priority selector. -/
@[expose] def TimeBound : Prop :=
  ∀ {n : ℕ} (I : Instance n) (hn : 0 < n)
    (s : Clock.Schedule I (priority hn) (720 / 1000)), (∫ z in (0 : ℝ)..1, speed s z) < 1

/-- Transfer the fixed-priority estimate to a pure first-eligible table. -/
theorem table_of_time (h : TimeBound) {n : ℕ} (I : Instance n) :
    ∃ e : FirstEligible n, (720 / 1000) * prophet I ≤ reward I (first e) := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · exact ⟨fun _ _ _ ↦ false, by simp [prophet, joint, best, reward, play]⟩
  obtain ⟨s⟩ := Clock.schedule_nonempty I (priority hn)
    (show (720 : ℝ) / 1000 ∈ Set.Ico 0 1 by constructor <;> norm_num)
  have hf := fits_of_integral s (h I hn s).le
  have hx (i v) : s.x i v ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(s.duration i v).1, s.duration_le zero_le_one hf i v⟩
  obtain ⟨e, he⟩ := Date.date_to_position I (Date.windows s.x)
  refine ⟨e, le_trans (le_of_eq ?_) he⟩
  rw [← priority_pay I hn]
  simp only [Date.payment, Date.windows_select I s.x hx, s.exactArea, Law.mean, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- A uniform time estimate gives the first-eligible guarantee. -/
theorem first_of_time (h : TimeBound) : (720 : ℝ) / 1000 ≤ c_first :=
  le_c_first fun _ I ↦ table_of_time h I

/-- The Bellman optimum dominates the endpoint first-eligible table on each
finite instance. The equality of infima transfers this comparison to general laws. -/
theorem first_le_full : c_first ≤ c_adaptive := by
  rw [c_adaptive_eq_c_finite]
  apply le_c_finite
  intro n hn I
  obtain ⟨e, he⟩ := position_endpoint I hn
  exact he.trans (reward_le_online I (first e))

end ProphetSeparation.Calibration

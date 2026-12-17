module

public import ProphetSeparation.Conflict.Actions
import Mathlib.Tactic.Linarith

/-!
# A finite lower bound for the adaptive optimum

The schedule has thirteen runs, ordered by increasing remaining competitor
count. Its two price cuts can differ because an adaptive policy remembers
whether the sure offer has gone by. `adaptive` checks this lower bound on
the full barrier instance using only 27 binary digits per run.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Conflict

open Upper Barrier.Example

/-- One run of identical decisions for the two subset states. -/
structure Run where
  count : ℕ
  gone : ℕ
  pending : ℕ
  wait : Bool

/-- Run lengths, rejected price counts in the two states and the decision
to continue if the sure label arrives. -/
def schedule : List Run := [
  ⟨59756000, 0, 0, false⟩,
  ⟨ 6822000, 0, 0, true⟩,
  ⟨ 4684000, 0, 1, true⟩,
  ⟨ 4524000, 0, 2, true⟩,
  ⟨ 4036000, 0, 3, true⟩,
  ⟨ 4554000, 0, 4, true⟩,
  ⟨ 4282000, 0, 5, true⟩,
  ⟨ 3986000, 0, 6, true⟩,
  ⟨  312000, 1, 6, true⟩,
  ⟨ 2568000, 1, 7, true⟩,
  ⟨ 2004000, 2, 7, true⟩,
  ⟨ 1002000, 2, 8, true⟩,
  ⟨ 1470000, 3, 8, true⟩]

/-- Compose the blocks in order of increasing remaining population. -/
def replay : List Run → Block
  | [] => .id
  | r :: rs => ((action r.gone r.pending r.wait).jump 27 r.count).seq (replay rs)

theorem replay_valid (rs : List Run) (h : rs.all (fun r ↦ r.count < 2^27) = true) :
    Valid profile.a (val tick) draw (replay rs) (rs.map Run.count).sum := by
  induction rs with
  | nil => exact valid_id
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [replay, List.map_cons, List.sum_cons]
    exact ((action_valid _ _ _).jump profile.base (nn _) h.1).seq
      (ih h.2) profile.base (nn _)

/-- Start with the sure label alone and read out the scaled pending value. -/
def finish (B : Block) : ℕ :=
  down B.b (down tick surePrice) + down B.c tick + B.d

theorem finish_le {B : Block} {n : ℕ} (h : Valid profile.a (val tick) draw B n) :
    val (finish B) ≤ scaled profile.a draw (val tick) n := by
  have hv := (h 0).2.1
  rw [solo, scaled_zero, Nat.zero_add, Nat.cast_zero, zero_add, one_mul,
    Block.pending, mul_zero, zero_add, ← val_sure] at hv
  rw [finish, val_add, val_add, ← val_sure]
  exact le_trans (add_le_add (add_le_add ((val_down _ _).trans
    (mul_le_mul_of_nonneg_left (val_down _ _) (nn _))) (val_down _ _)) le_rfl) hv

set_option maxHeartbeats 2000000 in
private theorem check : 1440367779 * 10^15 ≤ finish (replay schedule) := by
  decide +kernel

/-- Lower bound for the full-information adaptive optimum with all
one hundred million competitors and the sure label. -/
theorem adaptive : 1440367764 / 10^9 ≤ online instance8 := by
  have hr := replay_valid schedule (by decide +kernel)
  rw [show (schedule.map Run.count).sum = 10^8 by decide +kernel] at hr
  have h := le_trans (unit_mono check) (finish_le hr)
  rw [online_eq_live]
  norm_num [scaled, tick, val, unit, scale] at h
  linarith only [h]

end ProphetSeparation.Conflict

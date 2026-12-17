module

public import ProphetSeparation.Barrier.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite instance for comparing two online policies

Only label zero needs a flag. A successful ordinary offer is accepted
exactly when the distinguished label has already been seen.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.OneFlag

open Finset

/-- Probability of success for the distinguished label. -/
def phiP : ℝ := 1 / 65536
/-- Positive price of an ordinary label, half the distinguished mean. -/
def phiB : ℝ := 1 / 131072
/-- Probability of success for each ordinary label. -/
def phiR : ℝ := 29 / 262144

theorem p_pos : 0 < phiP := by norm_num [phiP]
theorem b_pos : 0 < phiB := by norm_num [phiB]
theorem r_pos : 0 < phiR := by norm_num [phiR]
theorem p_le : phiP ≤ 1 := by norm_num [phiP]
theorem r_le : phiR ≤ 1 := by norm_num [phiR]

/-- The positive price is paid with probability q. -/
def offer (x q : ℝ) (hx : 0 < x) (hq : 0 ≤ q) (hle : q ≤ 1) : Law where
  support := {0, x}
  mass v := if v = 0 then 1 - q else q
  value_nonneg v hv := by
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> linarith
  mass_nonneg v _ := by split <;> linarith
  total := by
    rw [sum_insert (by simpa using hx.ne), sum_singleton]
    simp [hx.ne']

theorem offer_mean (x q : ℝ) (hx : 0 < x) (hq : 0 ≤ q) (hle : q ≤ 1) (f : ℝ → ℝ) :
    (offer x q hx hq hle).mean f = (1-q) * f 0 + q * f x := by
  simp [Law.mean, offer, hx.ne, hx.ne']

/-- The 32768 independent draws have two possible positive prices. -/
def phiGame : Instance 32768 := fun j ↦
  if j = 0 then offer 1 phiP zero_lt_one p_pos.le p_le else offer phiB phiR b_pos r_pos.le r_le

theorem special (f : ℝ → ℝ) : (phiGame 0).mean f = (1-phiP) * f 0 + phiP * f 1 := by
  rw [phiGame, ite_eq_left rfl, offer_mean]

theorem ordinary {j : Fin 32768} (hj : j ≠ 0) (f : ℝ → ℝ) :
    (phiGame j).mean f = (1-phiR) * f 0 + phiR * f phiB := by
  rw [phiGame, ite_eq_right hj, offer_mean]

/-- A deterministic policy with one flag recording whether label zero has arrived. -/
def flag : Policy 32768 := fun h j x ↦
  decide (0 < x ∧ (j = 0 ∨ 0 ∈ h.map Prod.fst))

/-- Two histories with the same arrival flag give identical decisions,
even if the histories have different lengths. -/
theorem flag_eq {h h' : History 32768}
    (hs : 0 ∈ h.map Prod.fst ↔ 0 ∈ h'.map Prod.fst) :
    flag h = flag h' := by
  funext j x
  simp only [flag, hs]

end ProphetSeparation.OneFlag

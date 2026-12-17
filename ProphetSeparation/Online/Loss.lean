module

public import ProphetSeparation.Online.Game
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace ProphetSeparation.Online.Six
open WidthBarrier Finset

/-- After conditioning on the dates, only zero transitions and decisions on
the probe matter for a rule that always accepts a unit and declines zero. -/
structure Plan (s : ℕ) where
  update : ℕ → Fin s → Label → Fin s
  take : ℕ → Fin s → Bool

variable {s : ℕ} (p : Plan s)

/-- Eight times the conditional shortfall at the probe, weighted by the
number of remaining coin configurations. -/
def cost (m : ℕ) (b : Bool) : ℕ :=
  if b then (if m = 3 then 16 else if m = 2 then 4 else 0)
  else if m = 0 then 5 else if m = 1 then 2 else 0

def loss : ℕ → Pool → Fin s → ℕ
  | 0, _, _ => 0
  | k+1, S, y =>
    (if 5 ∈ S then k.factorial * cost (coins S) (p.take (5-k) y) else 0) +
    ∑ i ∈ S.erase 5, loss k (S.erase i) (p.update (5-k) y i)

def branch (k : ℕ) (S : Pool) (y : Fin s) (i : Label) (w : ℝ) : ℝ :=
  if i = 5 then (if p.take (5-k) y then 5/8 else V (S.erase i))
  else if i.val < 3 then (w+1)/2 else w

def W : ℕ → Pool → Fin s → ℝ
  | 0, _, _ => 0
  | k+1, S, y =>
    (∑ i ∈ S, branch p k S y i (W k (S.erase i) (p.update (5-k) y i))) / S.card

theorem W_nonneg (k : ℕ) (S : Pool) (y : Fin s) : 0 ≤ W p k S y := by
  induction k generalizing S y with
  | zero => exact le_rfl
  | succ k ih =>
    rw [W]
    refine div_nonneg (sum_nonneg fun i _ ↦ ?_) (Nat.cast_nonneg _)
    have := ih (S.erase i) (p.update (5-k) y i)
    unfold branch
    split
    · split
      · norm_num
      · exact (bounds _).1
    · split <;> positivity

def scale (k : ℕ) (S : Pool) : ℝ := k.factorial * 2 ^ coins S * 8

private theorem probe (S : Pool) (k : ℕ) (y : Fin s) (w : ℝ) :
    scale k S * (edge S 5 - branch p k S y 5 w) =
      ↑(k.factorial * cost (coins S) (p.take (5-k) y)) := by
  have h := coins_le S
  simp [edge,offer,branch,after,scale]
  cases p.take (5-k) y <;> interval_cases coins S <;> norm_num [solo,cost] <;> ring

/-- Exact integer accounting. On each failed coin both the number of
configurations and the number of orders decrease. -/
theorem accounting (k : ℕ) (S : Pool) (y : Fin s) (hs : S.card = k) :
    scale k S * (V S - W p k S y) = loss p k S y := by
  induction k generalizing S y with
  | zero => simp [card_eq_zero.mp hs,W,V,coins,solo,loss]
  | succ k ih =>
    let f := fun i ↦ branch p k S y i (W p k (S.erase i) (p.update (5-k) y i))
    let g := fun i ↦ scale k S * (edge S i - f i)
    have eq (i : Label) (hi : i ∈ S.erase 5) :
        g i = ↑(loss p k (S.erase i) (p.update (5-k) y i)) := by
      obtain ⟨hn,hm⟩ := mem_erase.mp hi
      rw [← ih _ _ (by rw [card_erase_of_mem hm,hs]; rfl)]
      unfold g f edge branch scale
      rw [offer]
      by_cases hc : i.val < 3
      · rw [← erase_coin hm hc,pow_succ]
        simp only [ite_eq_left hc,ite_eq_right hn,mean_coin,max_eq_right (bounds _).1,
          max_eq_left (bounds _).2]
        ring
      · simp [hc,hn,erase_other S hc,max_eq_right (bounds (S.erase i)).1]
    have factor : scale (k+1) S = scale k S * S.card := by
      simp [scale,hs,Nat.factorial_succ]
      ring
    calc
      _ = ∑ i ∈ S, g i := by
        rw [factor,W]
        change _ * (V S - (∑ i ∈ S, f i) / S.card) = _
        unfold g
        rw [← mul_sum,sum_sub_distrib,edge_sum,mul_assoc,mul_sub,
          mul_div_cancel₀ _ (by rw [hs]; positivity)]
      _ = _ := by
        rw [loss,Nat.cast_add,Nat.cast_sum,← sum_congr (s₂ := S.erase 5) rfl eq]
        by_cases h : 5 ∈ S
        · rw [ite_eq_left h,← add_sum_erase _ g h,show g 5 = _ from probe p S k y _]
        · simp [h]

theorem no_probe (k : ℕ) (S : Pool) (y : Fin s) (hs : S.card = k) (h : 5 ∉ S) :
    W p k S y = V S := by
  have hz : loss p k S y = 0 := by
    clear hs
    induction k generalizing S y with
    | zero => rfl
    | succ k ih =>
      rw [loss,ite_eq_right h,zero_add]
      exact sum_eq_zero fun _ _ ↦ ih _ _ (fun e ↦ h (mem_of_mem_erase e))
  have he := accounting p k S y hs
  rw [hz,Nat.cast_zero] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (by unfold scale; positivity))).symm

end ProphetSeparation.Online.Six

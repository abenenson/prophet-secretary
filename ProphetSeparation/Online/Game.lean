module

public import ProphetSeparation.WidthBarrier.Bridge
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Six independent offers

Three fair unit offers, two blanks, and one sure offer. The value depends
only on the number of coins still to come and whether the sure offer
is still to come. The recursion below includes every possible order.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Online.Six
open WidthBarrier Finset

/-- Fair unit offer. -/
def coin : Law where
  support := {0,1}
  mass _ := 1/2
  value_nonneg := by simp
  mass_nonneg := by intros; norm_num
  total := by norm_num

/-- Point mass at a nonnegative offer. -/
def sure (a : ℝ) (ha : 0 ≤ a) : Law where
  support := {a}
  mass _ := 1
  value_nonneg := by simpa using ha
  mass_nonneg := by simp
  total := by simp

/-- Labels 0–2 are coins, 3 and 4 blanks, and 5 the sure probe. -/
def game : Instance 6 := fun i ↦
  if i.val < 3 then coin else if i.val = 5 then sure (5/8) (by norm_num) else sure 0 le_rfl

abbrev Label := Fin 6
abbrev Pool := Finset Label

def coins (S : Pool) := (S.filter fun i ↦ i.val < 3).card

theorem coins_le (S : Pool) : coins S ≤ 3 := by
  have h : S.filter (fun i ↦ i.val < 3) ⊆ ({0,1,2} : Pool) := by
    intro i hi
    have := (mem_filter.mp hi).2
    fin_cases i <;> simp_all
  exact (card_le_card h).trans (by decide)

theorem erase_coin {S : Pool} {i : Label} (hi : i ∈ S) (hc : i.val < 3) :
    coins (S.erase i) + 1 = coins S := by
  unfold coins
  rw [filter_erase,card_erase_add_one (mem_filter.mpr ⟨hi,hc⟩)]

theorem erase_other {i : Label} (S : Pool) (hc : ¬i.val < 3) :
    coins (S.erase i) = coins S := by
  unfold coins
  rw [filter_erase,erase_eq_of_notMem (by simp [hc])]

@[simp] theorem mean_coin (f : ℝ → ℝ) : coin.mean f = (f 0 + f 1)/2 := by
  simp [Law.mean,coin]
  ring

@[simp] theorem mean_sure (a : ℝ) (ha : 0 ≤ a) (f : ℝ → ℝ) : (sure a ha).mean f = f a := by
  simp [Law.mean,sure]

theorem offer (i : Label) : game i =
    if i.val < 3 then coin else if i = 5 then sure (5/8) (by norm_num) else sure 0 le_rfl := by
  fin_cases i <;> norm_num [game]

def solo : ℕ → ℝ
  | 0 => 0
  | 1 => 1/2
  | 2 => 3/4
  | _ => 7/8

def live : ℕ → ℝ
  | 0 => 5/8
  | 1 => 23/32
  | 2 => 79/96
  | _ => 231/256

def V (S : Pool) : ℝ := if 5 ∈ S then live (coins S) else solo (coins S)

theorem bounds (S : Pool) : V S ∈ Set.Icc (0:ℝ) 1 := by
  have h := coins_le S
  unfold V
  split <;> interval_cases coins S <;> norm_num [live,solo]

theorem after (S : Pool) : V (S.erase 5) = solo (coins S) := by
  simp [V,erase_other S (i := 5) (by decide)]

def edge (S : Pool) (i : Label) :=
  (game i).mean fun v ↦ max v (V (S.erase i))

theorem edge_sum (S : Pool) : ∑ i ∈ S, edge S i = (S.card:ℝ) * V S := by
  let m := coins S
  let x := if (5:Label) ∈ S then live (m-1) else solo (m-1)
  let a := (x + 1)/2 - V S
  let b := max (5/8) (solo m) - V S
  have eq (i : Label) (hi : i ∈ S) : edge S i =
      V S + (if i.val < 3 then a else 0) + (if i = 5 then b else 0) := by
    unfold edge
    rw [offer]
    by_cases hc : i.val < 3
    · have hn : i ≠ 5 := by rintro rfl; exact (by decide : ¬ (5:Label).val < 3) hc
      have he : V (S.erase i) = x := by
        have hl := erase_coin hi hc
        have h' : coins (S.erase i) = m-1 := by unfold m; omega
        simp [V,x,h',Ne.symm hn]
      simp only [ite_eq_left hc,ite_eq_right hn,mean_coin,
        max_eq_right (bounds (S.erase i)).1,max_eq_left (bounds (S.erase i)).2]
      rw [he]
      unfold a
      ring
    by_cases hp : i = 5
    · subst i
      simp [after,b,m]
    · have he : V (S.erase i) = V S := by simp [V,Ne.symm hp,erase_other S hc]
      simp [hc,hp,he,max_eq_right (bounds S).1]
  rw [sum_congr rfl eq,sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,sum_ite_eq']
  change _ + (m:ℝ) * a + _ = _
  have hm : m ≤ 3 := coins_le S
  unfold a x b
  have hV : V S = (if (5:Label) ∈ S then live m else solo m) := rfl
  rw [hV]
  split <;> interval_cases m <;> norm_num [live,solo]

theorem bellman_eq (t : ℕ) (S : Pool) (hs : S.card = t) :
    bellman game t S = V S := by
  induction t generalizing S with
  | zero => simp [card_eq_zero.mp hs,bellman,V,coins,solo]
  | succ t ih =>
    rw [bellman,nextMean,div_eq_iff (by rw [hs]; positivity),mul_comm,← edge_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    simp only [edge,ih _ (by rw [card_erase_of_mem hi,hs]; rfl)]

/-- Full-memory optimum on the same six offers. -/
theorem online_eq : General.online (General.embed game) = 231/256 := by
  rw [General.online_embed,online,bellman_eq _ _ (by simp), V,ite_eq_left (mem_univ _)]
  have h : coins univ = 3 := by decide +kernel
  rw [h]; rfl

end ProphetSeparation.Online.Six

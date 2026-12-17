module

public import ProphetSeparation.Online.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace ProphetSeparation.Online
open Finset

open Flags

namespace Market
variable {n : ℕ} (m : Market n)

/-- Probability that the last b of k positions contain only labels from
the u remaining light identities. -/
def weight (k u b : ℕ) : ℝ := u.choose b / (k.choose b : ℝ)

theorem weight_mem {k u b : ℕ} (hu : u ≤ k) : weight k u b ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨by unfold weight; positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast Nat.choose_le_choose b hu

private theorem choose_down (k b : ℕ) :
    ((k-1).choose b : ℝ) * k = (k.choose b : ℝ) * ((k-b:ℕ):ℝ) := by
  cases k with
  | zero => simp
  | succ k => exact_mod_cast Nat.choose_mul_succ_eq k b

theorem weight_drop {k b : ℕ} (hb : b < k) (u : ℕ) :
    (k:ℝ) * weight k u b = weight (k-1) u b * ((k-b:ℕ):ℝ) := by
  have hp : 0 < (k.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hb.le
  have hm : 0 < ((k-1).choose b : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : b ≤ k-1)
  unfold weight
  field_simp
  linarith only [congrArg ((u.choose b : ℝ)*·) (choose_down k b)]

theorem weight_light (k u b : ℕ) (x : ℝ) (hx : u = 0 → x = 0) :
    weight k u b * ((u-b:ℕ):ℝ) * (x / u) = weight k (u-1) b * x := by
  by_cases hu : u = 0
  · by_cases hb : b = 0
    · rw [hx hu]; simp
    · simp [hu,weight,Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hb)]
  have he : weight k u b * ((u-b:ℕ):ℝ) = weight k (u-1) b * u := by
    unfold weight
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,choose_down]
  rw [he,mul_assoc,mul_div_cancel₀ _ (by positivity)]

theorem weight_lower {k u b : ℕ} (hu : u ≤ k) (hb : b ≤ k) :
    1 - ((k-u:ℕ):ℝ) * b / k ≤ weight k u b := by
  by_cases hz : b = 0
  · simp [weight,hz]
  have h : k.choose b ≤ u.choose b + (k-u)*(k-1).choose (b-1) := by
    induction hu using Nat.decreasingInduction with
    | self => simp
    | of_succ u h ih =>
      have he := Nat.choose_le_choose (b-1) (show u ≤ k-1 by omega)
      rw [Nat.choose_succ_left _ _ (by omega)] at ih
      rw [show k-u = k-(u+1)+1 by omega,add_mul,one_mul]
      omega
  have hp : 0 < (k.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hb
  have hk : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have he : ((k-1).choose (b-1) : ℝ)*k = (k.choose b : ℝ)*b := by
    have h₁ := choose_down k b
    rw [Nat.cast_sub hb] at h₁
    have h₂ : (k.choose b : ℝ) = ((k-1).choose (b-1):ℝ) + ((k-1).choose b:ℝ) := by
      exact_mod_cast (by rw [← Nat.choose_succ_left _ _ (by omega),Nat.sub_add_cancel (by omega)]
        : k.choose b = (k-1).choose (b-1) + (k-1).choose b)
    linarith only [h₁,congrArg (· * (k:ℝ)) h₂]
  have hr : (k.choose b : ℝ) ≤ u.choose b + ((k-u:ℕ):ℝ)*((k-1).choose (b-1) : ℝ) := by
    exact_mod_cast h
  unfold weight
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hr hk.le,congrArg (((k-u:ℕ):ℝ)*·) he]

/-- Conditional prefix expectation, multiplied by the probability of
the conditioning event. Each child now has exactly its own weight. -/
theorem weighted_row (C R : Finset (Fin n)) {k b : ℕ} (hk : k = C.card+R.card)
    (hb : b < k) (hr : b ≤ R.card) :
    let l := R.card-b
    k * (weight k R.card b * m.F false C l R) =
      (∑ i ∈ C, weight (k-1) R.card b *
        U (m.I i) false (m.W (C.erase i) l) (m.F false (C.erase i) l R)) +
      ∑ i ∈ R, weight (k-1) (R.card-1) b *
        U (m.I i) false (m.W C (l-1)) (m.F false C (l-1) (R.erase i)) := by
  intro l
  have he : ((k-b:ℕ):ℝ) = C.card+(l:ℝ) := by exact_mod_cast (by unfold l; omega : k-b = C.card+l)
  rw [← mul_assoc,weight_drop hb,he,mul_assoc,F_row,mul_add,← mul_sum,← mul_sum,
    ← mul_assoc,light,weight_light _ _ _ _ (fun h ↦ by rw [card_eq_zero.mp h]; simp)]

end Market

end ProphetSeparation.Online

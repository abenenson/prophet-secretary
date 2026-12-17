module

public import ProphetSeparation.Online.Offer
public import ProphetSeparation.Online.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace ProphetSeparation.Online
open Finset

open Flags

/-- Comparison game with named offers and anonymous slots drawn from
the uniform mixture of the light offers. The fallback is paid at expiry. -/
structure Market (n : ℕ) where
  I : Instance n
  L : Finset (Fin n)
  q : ℝ
  hq : 0 ≤ q

namespace Market
variable {n : ℕ} (m : Market n)

def Q := if h : 0 < m.L.card then mixture m.I m.L h else blank

theorem Q_gain (x : ℝ) (hx : 0 ≤ x) :
    gain m.Q x = (∑ i ∈ m.L, gain (m.I i) x) / m.L.card := by
  unfold Q
  split
  · exact mixture_mean _ _ _ _
  · simp [gain,card_eq_zero.mp (show m.L.card = 0 by omega),hx]

def aux : ℕ → Finset (Fin n) → ℝ
  | 0,_ => m.q
  | k+1,C =>
    ((∑ i ∈ C, T (m.I i) (aux k (C.erase i))) +
      ((k+1-C.card : ℕ):ℝ) * T m.Q (aux k C)) / ((k:ℝ)+1)

/-- Value with designated set C remaining and l active anonymous slots. -/
def W (C : Finset (Fin n)) (l : ℕ) := m.aux (C.card+l) C

@[simp] theorem empty : m.W ∅ 0 = m.q := by simp [W,aux]

theorem row (C : Finset (Fin n)) (l : ℕ) :
    ((C.card:ℝ)+l) * m.W C l =
      (∑ i ∈ C, T (m.I i) (m.W (C.erase i) l)) + l * T m.Q (m.W C (l-1)) := by
  by_cases h : C.card+l = 0
  · simp [card_eq_zero.mp (show C.card = 0 by omega),show l = 0 by omega]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h
  have hc : (C.card:ℝ)+l = k+1 := by exact_mod_cast hk
  rw [hc,W,hk,aux,mul_div_cancel₀ _ (by positivity),show k+1-C.card = l by omega]
  congr 1
  · exact sum_congr rfl fun i hi ↦ by rw [W,card_erase_of_mem hi,show C.card-1+l = k by
      have := card_pos.mpr ⟨i,hi⟩; omega]
  · by_cases hl : l = 0
    · simp [hl]
    · rw [W,show C.card+(l-1) = k by omega]

def v (l : ℕ) := m.W ∅ l

@[simp] theorem v_zero : m.v 0 = m.q := m.empty

theorem v_succ (l : ℕ) : m.v (l+1) = T m.Q (m.v l) := by
  apply mul_left_cancel₀ (by positivity : ((l:ℝ)+1) ≠ 0)
  simpa [v] using m.row ∅ (l+1)

theorem v_mono : Monotone m.v := by
  apply monotone_nat_of_le_succ
  intro l
  rw [v_succ]
  exact T_ge _ _

theorem v_ge (l : ℕ) : m.q ≤ m.v l := m.v_zero.symm.le.trans (m.v_mono (Nat.zero_le _))

theorem dominates (C : Finset (Fin n)) (l : ℕ) : m.v l ≤ m.W C l := by
  induction C using Finset.strongInductionOn generalizing l with
  | _ C ih =>
    by_cases he : C = ∅
    · subst C; exact le_rfl
    have cp := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    have h (a : ℕ) : C.card * m.v a ≤
        ∑ i ∈ C, T (m.I i) (m.W (C.erase i) a) := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun i hi ↦ (ih _ (erase_ssubset hi) a).trans (T_ge _ _)
    induction l with
    | zero =>
      have ht := m.row C 0
      simp only [Nat.cast_zero,zero_mul,add_zero] at ht
      exact le_of_mul_le_mul_left ((h 0).trans_eq ht.symm) (by positivity)
    | succ l hl =>
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (C.card:ℝ)+(l+1:ℕ))
      rw [row,add_mul]
      refine add_le_add (h _) (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [v_succ]; exact T_mono _ hl

theorem nn (C : Finset (Fin n)) (l : ℕ) : 0 ≤ m.W C l :=
  (m.hq.trans (m.v_ge l)).trans (m.dominates C l)

/-- Marginal contribution of one anonymous slot. -/
theorem marginal (C : Finset (Fin n)) (l : ℕ) :
    ((l:ℝ)+1) * (m.W C (l+1) - m.W C l) ≤ m.W C (l+1) := by
  induction C using Finset.strongInductionOn generalizing l with
  | _ C ih =>
    induction l with
    | zero => simpa using m.nn C 0
    | succ l hl =>
      have ha :
          ((l:ℝ)+2) * ((∑ i ∈ C, T (m.I i) (m.W (C.erase i) (l+2))) -
            ∑ i ∈ C, T (m.I i) (m.W (C.erase i) (l+1))) ≤
            ∑ i ∈ C, T (m.I i) (m.W (C.erase i) (l+2)) := by
        rw [← sum_sub_distrib,mul_sum]
        refine sum_le_sum fun i hi ↦ (T_step _ (m.nn _ _) (by positivity) ?_).trans (T_ge _ _)
        simpa only [Nat.cast_succ,add_assoc,one_add_one_eq_two] using ih _ (erase_ssubset hi) (l+1)
      have hb := T_step m.Q (m.nn C _) (by positivity) hl
      have h₁ := m.row C (l+2)
      have h₂ := m.row C (l+1)
      simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Nat.succ_sub_one,
        show l+2-1 = l+1 by omega] at h₁ h₂
      rw [Nat.cast_succ]
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (C.card:ℝ)+((l:ℝ)+2))
      linarith only [ha,mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (l:ℝ)+2),
        congrArg (((l:ℝ)+1)*·) h₁,congrArg (((l:ℝ)+2)*·) h₂]

theorem deletion (C : Finset (Fin n)) {a b : ℕ} (h : a ≤ b) :
    a * m.W C b ≤ b * m.W C a := by
  induction h with
  | refl => exact le_rfl
  | @step k hk ih =>
    change a ≤ k at hk
    by_cases hz : k = 0
    · simp [hz,show a = 0 by omega,m.nn]
    have hlt : 0 < (k:ℝ) := by positivity
    apply le_of_mul_le_mul_left _ hlt
    rw [Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left (m.marginal C k) (Nat.cast_nonneg (α := ℝ) a),
      mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (k:ℝ)+1)]

end Market

end ProphetSeparation.Online

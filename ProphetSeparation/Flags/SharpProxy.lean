module
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Harmonic losses for the finite pooling comparison
-/

@[expose] public noncomputable section
open Finset Real
namespace ProphetSeparation.SharpProxy

theorem factor {p : ℝ} (hp : 0 ≤ p) :
    (1-p) * (1+p^2/2) ≤ exp (-p) := by
  let F (x : ℝ) := 1 - (1-x)*exp x - x^2/2
  have hd (x : ℝ) : HasDerivAt F
      (0-((0-1)*exp x+(1-x)*exp x) - (↑(2:ℕ)*x^(2-1)*1)/2) x :=
    ((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_const x (1:ℝ)).sub
      (hasDerivAt_id' x)).mul (Real.hasDerivAt_exp x))).sub
      (((hasDerivAt_id' x).pow 2).div_const 2)
  have hm := monotone_of_hasDerivAt_nonneg hd (by
    intro x
    change (0:ℝ) ≤ 0-((0-1)*exp x+(1-x)*exp x) - (↑(2:ℕ)*x^(2-1)*1)/2
    have ht : 0 ≤ x*(exp x-1) := by
      rcases le_total 0 x with h|h
      · exact mul_nonneg h (sub_nonneg.mpr (Real.one_le_exp_iff.mpr h))
      · exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr (Real.exp_le_one_iff.mpr h))
    norm_num
    linarith only [ht])
  have hf := hm hp
  norm_num [F] at hf
  have he := mul_le_mul_of_nonneg_right hf (exp_pos (-p)).le
  have h1 := mul_le_mul_of_nonneg_right (add_one_le_exp (-p)) (sq_nonneg p)
  rw [sub_mul,mul_assoc (1-p),← exp_add,add_neg_cancel,exp_zero] at he
  linarith only [he,h1]

def q (r j : ℕ) : ℝ := if r ≤ j then 1/((j:ℝ)+1) else 0

theorem qmem (r j : ℕ) : q r j ∈ Set.Icc (0:ℝ) 1 := by
  unfold q
  split
  · exact ⟨by positivity, (div_le_one (by positivity)).mpr (by simp)⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem original (r N : ℕ) (hr : r < N) :
    (∏ j ∈ range N, (1-q r j)) = (r:ℝ) / N := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [prod_range_succ]
    rcases (Nat.lt_succ_iff.mp hr).eq_or_lt with h|h
    · subst r
      have hs : (∏ j ∈ range N, (1-q N j)) = 1 := by
        apply prod_eq_one
        intro j hj
        simp [q,not_le.mpr (mem_range.mp hj)]
      rw [hs, q,ite_eq_left le_rfl, Nat.cast_succ]
      field_simp
      ring
    · rw [ih h,q,ite_eq_left h.le,Nat.cast_succ]
      have hn : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
      field_simp
      ring

def fail (U : Finset ℕ) (r j : ℕ) : ℝ :=
  if j ∈ U then exp (-q r j) else 1-q r j

theorem row (U : Finset ℕ) (r : ℕ) (S : Finset ℕ) :
    (∏ j ∈ S, (1-q r j)) * (1+∑ j ∈ S ∩ U, (q r j)^2/2) ≤ ∏ j ∈ S, fail U r j := by
  rw [← filter_mem_eq_inter,sum_filter]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    let d (i : ℕ) := if i ∈ U then (q r i)^2/2 else 0
    have hd (i) : 0 ≤ d i := by unfold d; split <;> positivity
    have ha : 0 ≤ 1-q r j := sub_nonneg.mpr (qmem r j).2
    have hb : 0 ≤ ∏ i ∈ S, (1-q r i) :=
      prod_nonneg fun i _ => sub_nonneg.mpr (qmem r i).2
    have he : (1-q r j)*(1+d j) ≤ fail U r j := by
      unfold fail d
      split
      · exact factor (qmem r j).1
      · simp
    have hs := sum_nonneg (s:=S) (fun i _ => hd i)
    rw [prod_insert hj,prod_insert hj,sum_insert hj]
    apply le_trans _ (mul_le_mul he ih (mul_nonneg hb (add_nonneg zero_le_one hs))
      ((mul_nonneg ha (add_nonneg zero_le_one (hd j))).trans he))
    change (1-q r j) * _ * (1+(d j + ∑ i ∈ S, d i)) ≤ _
    have hz := mul_nonneg (mul_nonneg ha hb) (mul_nonneg (hd j) hs)
    dsimp [d] at *
    linarith only [hz]

theorem triangle (j : ℕ) : ∑ r ∈ range (j+1), (r:ℝ) = (j:ℝ)*(j+1)/2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    ring

theorem column (N j : ℕ) (hj : j < N) :
    (∑ r ∈ range N, (r:ℝ) / N * (q r j ^ 2 / 2)) =
      (1-1/((j:ℝ)+1))/(4*N) := by
  have he : ∑ r ∈ range N, (r:ℝ) / N * (q r j ^ 2 / 2) =
      ∑ r ∈ range (j+1), (r:ℝ) / N * (q r j ^ 2 / 2) := by
    symm
    apply sum_subset (range_mono hj)
    intro r _ hr
    simp [q,show ¬ r ≤ j by simp at hr; omega]
  rw [he]
  have hq (r : ℕ) (hr : r ∈ range (j+1)) : q r j = 1/((j:ℝ)+1) :=
    ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hr))
  rw [sum_congr (s₁:=range (j+1)) (s₂:=range (j+1)) rfl (fun r hr => congrArg (fun t : ℝ => (r:ℝ)/N * (t^2/2)) (hq r hr))]
  rw [← sum_mul,← sum_div,triangle]
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  field_simp
  ring

def value (N : ℕ) (U : Finset ℕ) : ℝ :=
  (∑ r ∈ range N, (1 - ∏ j ∈ range N, fail U r j)) / N

theorem example_gap (N : ℕ) (U : Finset ℕ) (hu : U ⊆ range N) :
    (∑ j ∈ U, (1-1/((j:ℝ)+1))) / (4*(N:ℝ)^2) ≤ value N ∅ - value N U := by
  unfold value
  rw [← sub_div, ← sum_sub_distrib]
  have he : ∑ j ∈ U, (1-1/((j:ℝ)+1))/(4*(N:ℝ)^2) =
      ((∑ j ∈ U, (1-1/((j:ℝ)+1))/(4*N))/N) := by
    rw [← sum_div,← sum_div,div_div,mul_assoc,← sq]
  rw [sum_div,he]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [sum_congr (s₁:=U) (s₂:=U) rfl (fun j hj => (column N j (mem_range.mp (hu hj))).symm)]
  rw [sum_comm]
  apply sum_le_sum
  intro r hr
  have h := row U r (range N)
  rw [inter_eq_right.mpr hu,original r N (mem_range.mp hr)] at h
  have hf : ∏ j ∈ range N, fail ∅ r j = (r:ℝ) / N := by
    simpa [fail] using original r N (mem_range.mp hr)
  rw [hf, ← mul_sum]
  linarith only [h]

theorem original_value {N : ℕ} (hn : 0 < N) :
    value N ∅ = ((N:ℝ)+1)/(2*N) := by
  have he (r : ℕ) (hr : r ∈ range N) :
      (∏ j ∈ range N, fail ∅ r j) = (r:ℝ) / N := by
    simpa [fail] using original r N (mem_range.mp hr)
  unfold value
  rw [sum_sub_distrib, sum_congr rfl he, ← sum_div, sum_const, nsmul_eq_mul,card_range]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [triangle,Nat.cast_succ]
  field_simp
  ring

theorem uniform_gap {k : ℕ} (U : Finset ℕ) (hu : U ⊆ range (2*k)) (hk : k ≤ U.card) :
    ((k:ℝ) - ∑ j ∈ range (2*k), 1/((j:ℝ)+1)) / (4*(↑(2*k):ℝ)^2) ≤
      value (2*k) ∅ - value (2*k) U := by
  apply le_trans _ (example_gap (2*k) U hu)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  exact sub_le_sub (Nat.cast_le.mpr hk)
    (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity))

end ProphetSeparation.SharpProxy

module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Selection and exponential loss estimates on finite sets
-/

@[expose] public noncomputable section
open Finset Real
namespace ProphetSeparation.Flags.Tail
variable {α : Type} [DecidableEq α]

theorem trim (S : Finset α) (r : α → ℝ) (hr : ∀ i ∈ S, 0 ≤ r i) (k : ℕ) :
    ∃ T ⊆ S, S.card ≤ T.card + k ∧
      ∃ t : ℝ, 0 ≤ t ∧ (∀ i ∈ T, r i ≤ t) ∧
      (k : ℝ)*t + ∑ i ∈ T, r i ≤ ∑ i ∈ S, r i := by
  induction k generalizing S with
  | zero =>
    refine ⟨S,Subset.rfl,by simp,∑ i ∈ S, r i,sum_nonneg hr,?_,by simp⟩
    exact fun i hi => single_le_sum hr hi
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      exact ⟨∅,Subset.rfl,by simp,0,le_rfl,by simp,by simp⟩
    obtain ⟨i,hi,hmax⟩ := exists_max_image S r h
    obtain ⟨T,ht,hc,t,ht0,hbound,hcost⟩ :=
      ih (S.erase i) (fun _ h' => hr _ (mem_of_mem_erase h'))
    refine ⟨T,ht.trans (erase_subset i S),?_,min t (r i),le_min ht0 (hr i hi),
      fun j hj => le_min (hbound _ hj) (hmax _ (mem_of_mem_erase (ht hj))),?_⟩
    · rw [card_erase_of_mem hi] at hc
      omega
    · have hm := mul_le_mul_of_nonneg_left (min_le_left t (r i)) (Nat.cast_nonneg k : (0:ℝ) ≤ k)
      rw [Nat.cast_succ,← add_sum_erase _ _ hi]
      linarith only [hcost,hm,min_le_right t (r i)]

theorem square_tail (S : Finset α) (r : α → ℝ) (hr : ∀ i ∈ S, 0 ≤ r i) (k : ℕ) :
    ∃ T ⊆ S, S.card ≤ T.card + k ∧
      4 * (k:ℝ) * ∑ i ∈ T, (r i)^2 ≤ (∑ i ∈ S, r i)^2 := by
  obtain ⟨T,ht,hc,t,ht0,hbound,hcost⟩ := trim S r hr k
  refine ⟨T,ht,hc,?_⟩
  have hsq : (∑ i ∈ T, (r i)^2) ≤ t * ∑ i ∈ T, r i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hbound i hi) (hr _ (ht hi))
  apply (mul_le_mul_of_nonneg_left hsq (by positivity : (0:ℝ) ≤ 4*k)).trans
  have hp : 0 ≤ ∑ i ∈ T, r i := sum_nonneg fun _ hi => hr _ (ht hi)
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hcost 2)
  nlinarith only [sq_nonneg ((k:ℝ)*t - ∑ i ∈ T, r i)]

theorem weighted (S : Finset α) (w v : α → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hv : ∀ i ∈ S, 0 ≤ v i) (k : ℕ) :
    ∃ T ⊆ S, S.card ≤ T.card + k ∧
      4 * (k:ℝ) * ∑ i ∈ T, w i * v i ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, v i := by
  obtain ⟨T,ht,hc,h⟩ := square_tail S (fun i => √(w i * v i)) (fun i _ => sqrt_nonneg _) k
  have he (i) (hi : i ∈ S) := sq_sqrt (mul_nonneg (hw i hi) (hv i hi))
  refine ⟨T,ht,hc,?_⟩
  rw [← sum_congr (s₂:=T) (s₁:=T) rfl (fun i hi => he i (ht hi))]
  exact h.trans (sum_sq_le_sum_mul_sum_of_sq_le_mul S hw hv (fun i hi => (he i hi).le))

theorem weighted_of_sum_le_one (S : Finset α) (w v : α → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hv : ∀ i ∈ S, 0 ≤ v i)
    (h : ∑ i ∈ S, w i ≤ 1) (k : ℕ) :
    ∃ T ⊆ S, S.card ≤ T.card + k ∧
      4 * (k:ℝ) * ∑ i ∈ T, w i * v i ≤ ∑ i ∈ S, v i := by
  obtain ⟨T,ht,hc,hh⟩ := weighted S w v hw hv k
  exact ⟨T,ht,hc,hh.trans (mul_le_of_le_one_left (sum_nonneg hv) h)⟩

theorem eighth (S : Finset α) (w z v : α → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hz : ∀ i ∈ S, 0 ≤ z i) (hv : ∀ i ∈ S, 0 ≤ v i)
    (h : ∑ i ∈ S, w i ≤ 1) (h' : ∑ i ∈ S, z i ≤ 2)
    (m d : ℕ) (hm : 0 < m) :
    ∃ T ⊆ S, S.card ≤ T.card + (m+d) ∧
      8 * (d:ℝ) * ((∑ i ∈ T, (w i + z i ^ 2) * v i)/2) ≤
      (1 + 1/(m:ℝ)) * ∑ i ∈ S, v i := by
  obtain ⟨R,hr,hc,hh⟩ := square_tail S z hz m
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hz2 : ∑ i ∈ R, z i ^ 2 ≤ 1/(m:ℝ) := by
    apply (le_div_iff₀ hm').mpr
    linarith only [hh,pow_le_pow_left₀ (sum_nonneg hz) h' 2]
  have hw' : ∑ i ∈ R, (w i + z i ^ 2) ≤ 1 + 1/(m:ℝ) := by
    rw [sum_add_distrib]
    exact add_le_add ((sum_le_sum_of_subset_of_nonneg hr (fun i hi _ => hw i hi)).trans h) hz2
  obtain ⟨T,ht,htc,hx⟩ := weighted R (fun i => w i + z i ^ 2) v
    (fun i hi => add_nonneg (hw i (hr hi)) (sq_nonneg _)) (fun i hi => hv i (hr hi)) d
  refine ⟨T,ht.trans hr,by omega,?_⟩
  have hy := hx.trans (mul_le_mul hw' (sum_le_sum_of_subset_of_nonneg hr
    (fun i hi _ => hv i hi)) (sum_nonneg fun i hi => hv i (hr hi)) (by positivity))
  linarith only [hy]

theorem atom_loss {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    1 - (1 - p) * exp p ≤ (p ^ 2 + p ^ 3)/2 := by
  linarith only [mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg hp) (sub_nonneg.mpr hp')]

theorem block {l r : ℝ} (h : l ≤ r) :
    (r-l)^2 ≤ (exp (-l) - exp (-r)) * (exp r - exp l) := by
  have ha : 0 ≤ (r-l)/2 := by linarith
  have hb := pow_le_pow_left₀ ha (self_le_sinh_iff.mpr ha) 2
  rw [sinh_eq] at hb
  have eq (x : ℝ) : exp x ^ 2 = exp (2*x) := by rw [sq, ← exp_add,two_mul]
  have he : (exp ((r-l)/2) - exp (-((r-l)/2))) ^ 2 =
      (exp (-l) - exp (-r)) * (exp r - exp l) := by
    rw [sub_sq,eq,eq, mul_assoc (2:ℝ), ← exp_add, add_neg_cancel,exp_zero,
      mul_sub,sub_mul,sub_mul,← exp_add,← exp_add,← exp_add,← exp_add]
    rw [show 2*((r-l)/2) = -l+r by ring,show 2*(-((r-l)/2)) = -r+l by ring,
      neg_add_cancel,neg_add_cancel,exp_zero]
    ring
  rw [div_pow,div_pow,he] at hb
  linarith only [hb]

theorem exp_trapezoid {x : ℝ} (hx : 0 ≤ x) :
    2*(exp x - 1) ≤ x*(exp x + 1) := by
  let F (t : ℝ) := t*(exp t + 1) - 2*(exp t - 1)
  have hd (t : ℝ) : HasDerivAt F
      (1*(exp t+1) + t*exp t - 2*exp t) t :=
    ((hasDerivAt_id' t).mul ((Real.hasDerivAt_exp t).add_const 1)).sub
      (((Real.hasDerivAt_exp t).sub_const 1).const_mul 2)
  have hm := monotone_of_hasDerivAt_nonneg hd (by
    intro t
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (exp_pos t).le
    rw [← exp_add,neg_add_cancel,exp_zero] at he
    change (0:ℝ) ≤ 1*(exp t+1) + t*exp t - 2*exp t
    linarith only [he])
  have h := hm hx
  simpa [F,sub_nonneg] using h

theorem half_upper {l r : ℝ} (h : l ≤ r) :
    (2 * (exp (r/2) - exp (l/2))) ^ 2 ≤ (r-l) * (exp r - exp l) := by
  have he := mul_le_mul_of_nonneg_right
    (exp_trapezoid (show 0 ≤ r/2-l/2 by linarith)) (exp_pos (l/2)).le
  rw [mul_assoc, sub_mul, ← exp_add, sub_add_cancel, one_mul, mul_assoc,
    add_mul, ← exp_add, sub_add_cancel, one_mul] at he
  have he' := mul_le_mul_of_nonneg_right he
    (sub_nonneg.mpr (exp_le_exp.mpr (show l/2 ≤ r/2 by linarith)))
  have eq (x : ℝ) : exp x = exp (x/2)^2 := by
    rw [sq, ← exp_add, add_halves]
  conv_rhs => rw [eq r,eq l]
  linarith only [he']

theorem half_lower {l r : ℝ} (h : l ≤ r) :
    (r-l)^2 ≤ (2 * (exp (-(l/2)) - exp (-(r/2)))) * (2*(exp (r/2) - exp (l/2))) := by
  linarith only [block (show l/2 ≤ r/2 by linarith)]

omit [DecidableEq α] in
theorem cubic (S : Finset α) (p z b t : α → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hz : ∀ i ∈ S, 0 ≤ z i)
    (hb : ∀ i ∈ S, 0 ≤ b i) (ht : ∀ i ∈ S, 0 ≤ t i)
    (hl : ∀ i ∈ S, (p i)^2 ≤ z i * t i)
    (hu : ∀ i ∈ S, (t i)^2 ≤ p i * b i) :
    (∑ i ∈ S, p i)^3 ≤ (∑ i ∈ S, z i)^2 * ∑ i ∈ S, b i := by
  have h1 := sum_sq_le_sum_mul_sum_of_sq_le_mul S hz ht hl
  have h2 := sum_sq_le_sum_mul_sum_of_sq_le_mul S hp hb hu
  rcases (sum_nonneg hp).eq_or_lt with h|h
  · rw [← h, zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg hb)
  apply le_of_mul_le_mul_left _ h
  have h3 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [mul_pow] at h3
  linarith only [h3,mul_le_mul_of_nonneg_left h2 (sq_nonneg (∑ i ∈ S, z i))]

theorem price_loss (S : Finset α) (p : α → ℝ) (hp : ∀ i ∈ S, p i ∈ Set.Icc (0:ℝ) 1) :
    1 - ∏ i ∈ S, ((1-p i)*exp (p i)) ≤ ∑ i ∈ S, ((p i)^2+(p i)^3)/2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have h := hp i (mem_insert_self _ _)
    have ht : ∀ j ∈ S, p j ∈ Set.Icc (0:ℝ) 1 := fun j hj => hp j (mem_insert_of_mem hj)
    have hf (j) (hj : j ∈ S) := mul_nonneg (sub_nonneg.mpr (ht j hj).2) (exp_pos (p j)).le
    have hb : (∏ j ∈ S, ((1-p j)*exp (p j))) ≤ 1 := by
      refine Finset.prod_le_one₀ hf fun j _ => ?_
      have he := mul_le_mul_of_nonneg_right (add_one_le_exp (-p j)) (exp_pos (p j)).le
      rw [← exp_add,neg_add_cancel,exp_zero] at he
      linarith only [he]
    have hf' := mul_le_mul_of_nonneg_right (add_one_le_exp (-p i)) (exp_pos (p i)).le
    rw [← exp_add,neg_add_cancel,exp_zero] at hf'
    have hq : (1-p i)*exp (p i) ≤ 1 := by linarith only [hf']
    rw [prod_insert hi,sum_insert hi]
    linarith only [atom_loss h.1 h.2, ih ht, mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hb)]

variable {β : Type}
theorem integrate_loss (T : Finset α) (D : Finset β) (p B : β → α → ℝ)
    (c : β → ℝ) (w : α → ℝ)
    (hc : ∀ x ∈ D, 0 ≤ c x)
    (hp : ∀ x ∈ D, ∀ i ∈ T, p x i ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ x ∈ D, ∀ i ∈ T, ((p x i)^2+(p x i)^3)/2 ≤ w i * B x i) :
    (∑ x ∈ D, c x * (1 - ∏ i ∈ T, ((1-p x i)*exp (p x i)))) ≤
      ∑ i ∈ T, w i * ∑ x ∈ D, c x * B x i := by
  simp only [mul_sum]
  rw [sum_comm (s := T)]
  apply sum_le_sum
  intro x hx
  apply (mul_le_mul_of_nonneg_left (price_loss T (p x) (hp x hx)) (hc x hx)).trans
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm (w i)]
  exact mul_le_mul_of_nonneg_left (hb x hx i hi) (hc x hx)

end ProphetSeparation.Flags.Tail

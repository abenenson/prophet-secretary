module
public import ProphetSeparation.Flags.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Selection along simultaneous jumps in a chain of tails
-/

@[expose] public noncomputable section
open Finset Real
namespace ProphetSeparation.Flags.Tail
variable {α : Type} [DecidableEq α]

private theorem scale_sq {x a b u : ℝ} (h : x^2 ≤ a*b) :
    (u*x)^2 ≤ (u*a)*(u*b) := by
  rw [mul_pow, mul_mul_mul_comm u a u b, ← sq]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

omit [DecidableEq α] in
theorem chain (S : Finset α) (p : ℕ → α → ℝ) (n : ℕ)
    (zero : ∀ i ∈ S, p 0 i = 0)
    (inc : ∀ j < n, ∀ i ∈ S, p j i ≤ p (j+1) i) :
    ∃ (w z : α → ℝ) (B : ℕ → α → ℝ),
      (∀ i ∈ S, 0 ≤ w i) ∧ (∀ i ∈ S, 0 ≤ z i) ∧
      (∑ i ∈ S, w i) = 1 - exp (-(∑ i ∈ S, p n i)) ∧ (∑ i ∈ S, z i) ≤ 2 ∧
      ∀ r ≤ n, (∑ i ∈ S, B r i) = exp (∑ i ∈ S, p r i) - 1 ∧
        ∀ i ∈ S, 0 ≤ B r i ∧ (p r i)^2 ≤ w i * B r i ∧ (p r i)^3 ≤ (z i)^2 * B r i := by
  let s (j : ℕ) := ∑ i ∈ S, p j i
  have s0 : s 0 = 0 := sum_eq_zero zero
  have up (j) (hj : j < n) : s j ≤ s (j+1) := sum_le_sum (inc j hj)
  let q (j : ℕ) (i : α) := (p (j+1) i - p j i) * (s (j+1) - s j)⁻¹
  have hq (j) (hj : j < n) (i) (hi : i ∈ S) : 0 ≤ q j i :=
    mul_nonneg (sub_nonneg.mpr (inc j hj i hi)) (inv_nonneg.mpr (sub_nonneg.mpr (up j hj)))
  let d (f : ℝ → ℝ) (i : α) (j : ℕ) := q j i * (f (s (j+1)) - f (s j))
  let F (f : ℝ → ℝ) (r : ℕ) (i : α) := ∑ j ∈ range r, d f i j
  have tot (f : ℝ → ℝ) (r) (hr : r ≤ n) :
      ∑ i ∈ S, F f r i = f (s r) - f 0 := by
    unfold F
    rw [sum_comm, ← s0, ← sum_range_sub (fun j => f (s j)) r]
    refine sum_congr rfl fun j hj => ?_
    unfold d q
    rw [← sum_mul, ← sum_mul, sum_sub_distrib]
    change (s (j+1) - s j) * _ * _ = _
    rcases (up j (lt_of_lt_of_le (mem_range.mp hj) hr)).eq_or_lt with he|he
    · simp [he]
    · rw [mul_inv_cancel₀ (sub_ne_zero.mpr he.ne'), one_mul]
  have mass (i) (hi : i ∈ S) (r) (hr : r ≤ n) : F id r i = p r i := by
    calc
      _ = ∑ j ∈ range r, (p (j+1) i - p j i) := by
        refine sum_congr rfl fun j hj => ?_
        have jn := lt_of_lt_of_le (mem_range.mp hj) hr
        change (p (j+1) i - p j i) * _ * (s (j+1) - s j) = _
        rcases (up j jn).eq_or_lt with he|he
        · have hz : ∑ a ∈ S, (p (j+1) a - p j a) = 0 := by
            rw [sum_sub_distrib]; exact sub_eq_zero.mpr he.symm
          rw [(sum_eq_zero_iff_of_nonneg (fun a ha => sub_nonneg.mpr (inc j jn a ha))).mp
            hz i hi, zero_mul, zero_mul]
        · rw [mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr he.ne'), mul_one]
      _ = _ := by rw [sum_range_sub (fun j => p j i), zero i hi, sub_zero]
  let a (t : ℝ) := -exp (-t)
  let b (t : ℝ) := -2 * exp (-(t/2))
  let c (t : ℝ) := 2 * exp (t/2)
  have ha : Monotone a := fun _ _ h => neg_le_neg (exp_le_exp.mpr (neg_le_neg h))
  have hb : Monotone b := fun _ _ h => mul_le_mul_of_nonpos_left
    (exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right h (by norm_num)))) (by norm_num)
  have hc : Monotone c := fun _ _ h => mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (div_le_div_of_nonneg_right h (by norm_num))) (by norm_num)
  have pos {f : ℝ → ℝ} (hf : Monotone f) (i) (hi : i ∈ S) (j) (hj : j ∈ range n) :
      0 ≤ d f i j := mul_nonneg (hq j (mem_range.mp hj) i hi)
        (sub_nonneg.mpr (hf (up j (mem_range.mp hj))))
  refine ⟨F a n, F b n, F exp, fun i hi => sum_nonneg (pos ha i hi),
    fun i hi => sum_nonneg (pos hb i hi), ?_, ?_, ?_⟩
  · rw [tot a n le_rfl]; simp [a,s, sub_eq_add_neg, add_comm]
  · rw [tot b n le_rfl]; unfold b
    rw [zero_div, neg_zero, exp_zero]; linarith [exp_pos (-(s n/2))]
  intro r hr
  refine ⟨by rw [tot exp r hr, exp_zero], ?_⟩
  intro i hi
  have nn {f : ℝ → ℝ} (hf : Monotone f) (j) (hj : j ∈ range r) :=
    pos hf i hi j (range_mono hr hj)
  have mono {f : ℝ → ℝ} (hf : Monotone f) : F f r i ≤ F f n i :=
    sum_le_sum_of_subset_of_nonneg (range_mono hr) (fun j hj _ => pos hf i hi j hj)
  have hB : 0 ≤ F exp r i := sum_nonneg (nn exp_monotone)
  refine ⟨hB, ?_, ?_⟩
  · rw [← mass i hi r hr]
    apply le_trans _ (mul_le_mul_of_nonneg_right (mono ha) hB)
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul (range r) (nn ha) (nn exp_monotone) ?_
    intro j hj
    unfold d a
    rw [neg_sub_neg]
    exact scale_sq (block (up j (lt_of_lt_of_le (mem_range.mp hj) hr)))
  · rw [← mass i hi r hr]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg (nn hb)) (mono hb) 2) hB)
    refine cubic (range r) (d id i) (d b i) (d exp i) (d c i)
      (nn monotone_id) (nn hb) (nn exp_monotone) (nn hc) ?_ ?_
    · intro j hj
      unfold d b c
      rw [← mul_sub, ← mul_sub, neg_mul, ← mul_neg, neg_sub]
      exact scale_sq (half_lower (up j (lt_of_lt_of_le (mem_range.mp hj) hr)))
    · intro j hj
      unfold d c
      rw [← mul_sub]
      exact scale_sq (half_upper (up j (lt_of_lt_of_le (mem_range.mp hj) hr)))

private theorem reserve (S : Finset α) (w z v : α → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hz : ∀ i ∈ S, 0 ≤ z i) (hv : ∀ i ∈ S, 0 ≤ v i)
    (h' : ∑ i ∈ S, z i ≤ 2)
    (m d : ℕ) (hm : 0 < m) :
    ∃ T ⊆ S, S.card ≤ T.card + (m+d) ∧
      8 * (d:ℝ) * ((∑ i ∈ T, (w i + z i ^ 2) * v i)/2) ≤
      ((∑ i ∈ S, w i) + 1/(m:ℝ)) * ∑ i ∈ S, v i := by
  obtain ⟨R,hr,hc,hh⟩ := square_tail S z hz m
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hz2 : ∑ i ∈ R, z i ^ 2 ≤ 1/(m:ℝ) := by
    apply (le_div_iff₀ hm').mpr
    linarith only [hh,pow_le_pow_left₀ (sum_nonneg hz) h' 2]
  have hw' : ∑ i ∈ R, (w i + z i ^ 2) ≤ (∑ i ∈ S, w i) + 1/(m:ℝ) := by
    rw [sum_add_distrib]
    exact add_le_add (sum_le_sum_of_subset_of_nonneg hr (fun i hi _ => hw i hi)) hz2
  obtain ⟨T,ht,htc,hx⟩ := weighted R (fun i => w i + z i ^ 2) v
    (fun i hi => add_nonneg (hw i (hr hi)) (sq_nonneg _)) (fun i hi => hv i (hr hi)) d
  refine ⟨T,ht.trans hr,by omega,?_⟩
  have h : 0 ≤ ∑ i ∈ S, w i := sum_nonneg hw
  have hy := hx.trans (mul_le_mul hw' (sum_le_sum_of_subset_of_nonneg hr
    (fun i hi _ => hv i hi)) (sum_nonneg fun i hi => hv i (hr hi)) (by positivity))
  linarith only [hy]

/-- Weighted comparison for every finite chain of tails. The price width times
the exponential failure probability is the weight c. The set T is omitted. -/
theorem pooled (S : Finset α) (p : ℕ → α → ℝ) (n : ℕ)
    (zero : ∀ i ∈ S, p 0 i = 0)
    (inc : ∀ j < n, ∀ i ∈ S, p j i ≤ p (j+1) i)
    (hp : ∀ j ≤ n, ∀ i ∈ S, p j i ∈ Set.Icc (0:ℝ) 1)
    (c : ℕ → ℝ) (hc : ∀ j ≤ n, 0 ≤ c j)
    (k m d : ℕ) (hm : 0 < m) :
    let W := 1 - exp (-(∑ i ∈ S, p n i))
    let P₀ := ∑ j ∈ range (n+1), c j * (exp (∑ i ∈ S, p j i) - 1)
    let L := fun T : Finset α =>
      ∑ j ∈ range (n+1), c j * (1 - ∏ i ∈ T, ((1-p j i)*exp (p j i)))
    (∃ T ⊆ S, S.card ≤ T.card + k ∧ 4 * (k:ℝ) * L T ≤ W * P₀) ∧
    (∃ T ⊆ S, S.card ≤ T.card + (m+d) ∧ 8 * (d:ℝ) * L T ≤ (W + 1/(m:ℝ)) * P₀) := by
  intro W P₀ L
  obtain ⟨w,z,B,hw,hz,h1,h2,hB⟩ := chain S p n zero inc
  let D := range (n+1)
  have bound {j : ℕ} (hj : j ∈ D) : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  let v := fun i => ∑ j ∈ D, c j * B j i
  have hv : ∀ i ∈ S, 0 ≤ v i := fun i hi => sum_nonneg fun j hj =>
    mul_nonneg (hc j (bound hj)) ((hB j (bound hj)).2 i hi).1
  have hv0 : ∑ i ∈ S, v i = P₀ := by
    unfold v
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_sum, (hB j (bound hj)).1]
  have cost (T : Finset α) (ht : T ⊆ S) (a : α → ℝ)
      (ha : ∀ j ≤ n, ∀ i ∈ S, ((p j i)^2+(p j i)^3)/2 ≤ a i * B j i) :
      L T ≤ ∑ i ∈ T, a i * v i :=
    integrate_loss T D p B c a (fun j hj => hc j (bound hj))
      (fun j hj i hi => hp j (bound hj) i (ht hi))
      (fun j hj i hi => ha j (bound hj) i (ht hi))
  have he : (∑ i ∈ S, w i) = W := h1
  rw [← hv0, ← he]
  constructor
  · obtain ⟨T,ht,hs,hl⟩ := weighted S w v hw hv k
    refine ⟨T,ht,hs, le_trans (mul_le_mul_of_nonneg_left (cost T ht w ?_) (by positivity)) hl⟩
    intro j hj i hi
    have h := mul_le_mul_of_nonneg_left (hp j hj i hi).2 (sq_nonneg (p j i))
    linarith only [h, ((hB j hj).2 i hi).2.1]
  · obtain ⟨T,ht,hs,hl⟩ := reserve S w z v hw hz hv h2 m d hm
    refine ⟨T,ht,hs, le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hl⟩
    have hwz := cost T ht (fun i => (w i + z i ^ 2) / 2) (by
      intro j hj i hi
      obtain ⟨_,u,t⟩ := (hB j hj).2 i hi
      linarith only [u,t])
    apply hwz.trans
    simp only [div_eq_mul_inv, sum_mul]
    exact le_of_eq (sum_congr rfl fun i _ => by ring)

end ProphetSeparation.Flags.Tail

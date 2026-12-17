module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Sequential guesses with charged advice

The argument first freezes a possible message and advice. Each guess may then use the
true higher coordinates. A union bound over the possible messages and advice allows
the actual encoder to depend on all random bits.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.PolyMemory

open Finset Function
open scoped BigOperators

variable {G B D : Type*} [Fintype G] [LinearOrder G] [Fintype B] [Nonempty B]
  [Fintype D]

private lemma expose (i : G) (F : (G → B) → ℝ) :
    (𝔼 w, F w) = 𝔼 w, 𝔼 b : B, F (update w i b) := by
  let e : ((G → B) × B) ≃ ((G → B) × B) :=
    { toFun := fun z ↦ (update z.1 i z.2, z.1 i)
      invFun := fun z ↦ (update z.1 i z.2, z.1 i)
      left_inv := fun z ↦ by simp [update_idem]
      right_inv := fun z ↦ by simp [update_idem] }
  trans 𝔼 w, 𝔼 _ : B, F w
  · simp
  rw [← expect_product', ← expect_product', univ_product_univ]
  exact Fintype.expect_equiv e _ _ fun z ↦ by simp [e, update_idem]

/-- A prescribed collection of correct guesses has at most the product of
the single-coordinate probabilities, even with access to true higher counts. -/
theorem prescribed {A : Finset G} {p : ℝ} (hp : 0 ≤ p)
    (hit : (G → B) → G → ℝ)
    (hn : ∀ w i, 0 ≤ hit w i)
    (indep : ∀ w i j, i < j → ∀ b, hit (update w i b) j = hit w j)
    (atom : ∀ w, ∀ i ∈ A, (𝔼 b, hit (update w i b) i) ≤ p) :
    (𝔼 w, ∏ i ∈ A, hit w i) ≤ p^A.card := by
  induction A using Finset.induction_on_min with
  | empty => simp
  | insert i A hi ih =>
    have hout : i ∉ A := fun h ↦ lt_irrefl i (hi i h)
    rw [card_insert_of_notMem hout, pow_succ', expose i]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (ih (fun w j hj ↦ atom w j (mem_insert_of_mem hj))) hp)
    rw [mul_expect]
    refine expect_le_expect fun w _ ↦ ?_
    have he (b : B) : (∏ j ∈ A, hit (update w i b) j) = ∏ j ∈ A, hit w j :=
      prod_congr rfl fun j hj ↦ indep w i j (hi j hj) b
    simp only [prod_insert hout, he, ← expect_mul]
    exact mul_le_mul_of_nonneg_right (atom w i (mem_insert_self ..))
      (prod_nonneg fun j _ ↦ hn w j)

/-- The errors made by one fixed choice of advice. -/
def mistakes (A : Finset G) (hit : (G → B) → G → ℝ) (w : G → B) :=
  A.filter fun i ↦ hit w i ≠ 1

omit [Fintype G] [Fintype B] [Nonempty B] in
private lemma error_term (A : Finset G) (hit : (G → B) → G → ℝ)
    (w : G → B) : (∏ i ∈ A \ mistakes A hit w, hit w i) = 1 := by
  refine prod_eq_one fun i hi ↦ ?_
  obtain ⟨h,h'⟩ := mem_sdiff.mp hi
  exact of_not_not fun hn ↦ h' (mem_filter.mpr ⟨h,hn⟩)

omit [Fintype G] in
private lemma binomial (A : Finset G) (q : ℝ) :
    (∑ U ∈ A.powerset, q^U.card * (1-q)^(A \ U).card) = 1 := by
  simpa only [prod_const, show q + (1-q) = 1 by ring, one_pow] using
    (prod_add (fun _ ↦ q) (fun _ ↦ 1-q) A).symm

private def charge (A : Finset G) (r : ℝ) (hit : D → (G → B) → G → ℝ)
    (w : G → B) (U : Finset G) (d : D) :=
  if (U.card : ℝ) ≤ r then ∏ i ∈ A \ U, hit d w i else 0

omit [Fintype G] [Fintype B] [Nonempty B] in
private lemma charge_covers (A : Finset G) {r : ℝ} (hr : 0 ≤ r)
    (hit : D → (G → B) → G → ℝ) (hn : ∀ d w i, 0 ≤ hit d w i)
    (w : G → B) (d : D) :
    r ≤ (mistakes A (hit d) w).card +
      r * ∑ U ∈ A.powerset, ∑ a, charge A r hit w U a := by
  have h (U : Finset G) (a : D) : 0 ≤ charge A r hit w U a := by
    unfold charge
    split
    · exact prod_nonneg fun _ _ ↦ hn ..
    · exact le_rfl
  have hsum (U : Finset G) : 0 ≤ ∑ a, charge A r hit w U a :=
    sum_nonneg fun a _ ↦ h U a
  rcases le_total r ((mistakes A (hit d) w).card : ℝ) with hl | hl
  · exact hl.trans (le_add_of_nonneg_right
      (mul_nonneg hr (sum_nonneg fun U _ ↦ hsum U)))
  have hu : mistakes A (hit d) w ∈ A.powerset := mem_powerset.mpr (filter_subset ..)
  have he := (single_le_sum (f := charge A r hit w _) (fun a _ ↦ h _ a)
    (mem_univ d)).trans (single_le_sum (fun U _ ↦ hsum U) hu)
  rw [charge, ite_eq_left hl, error_term] at he
  exact (le_mul_of_one_le_right hr he).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

/-- Augmented indexing with a finite advice alphabet. The binomial weight bounds
the cost of each small error set after the union bound over the whole alphabet.
The encoder is arbitrary and may depend on more than just the counts. -/
theorem sequential_errors (A : Finset G) {p q r : ℝ} (hp : 0 ≤ p)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r)
    (hit : D → (G → B) → G → ℝ) (hn : ∀ d w i, 0 ≤ hit d w i)
    (indep : ∀ d w i j, i < j → ∀ b, hit d (update w i b) j = hit d w j)
    (atom : ∀ d w, ∀ i ∈ A, (𝔼 b, hit d (update w i b) i) ≤ p)
    (budget : ∀ U ⊆ A, (U.card : ℝ) ≤ r →
      Fintype.card D * p^(A \ U).card ≤ q^U.card * (1-q)^(A \ U).card / 2)
    (encode : (G → B) → D) :
    r/2 ≤ 𝔼 w, ((mistakes A (hit (encode w)) w).card : ℝ) := by
  have aux (U) (hu : U ∈ A.powerset) :
      (𝔼 w, ∑ d, charge A r hit w U d) ≤ q^U.card * (1-q)^(A \ U).card / 2 := by
    rw [expect_sum_comm]
    by_cases hl : (U.card : ℝ) ≤ r
    · simp only [charge, ite_eq_left hl]
      refine le_trans ?_ (budget U (mem_powerset.mp hu) hl)
      rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
      exact sum_le_sum fun d _ ↦ prescribed hp (hit d) (hn d) (indep d)
        (fun w i hi ↦ atom d w i (mem_sdiff.mp hi).1)
    · simp only [charge, ite_eq_right hl, expect_const_zero, sum_const_zero]
      exact div_nonneg (mul_nonneg (pow_nonneg hq.1 _) (pow_nonneg (sub_nonneg.mpr hq.2) _))
        (by norm_num)
  have hsum := sum_le_sum aux
  simp only [div_eq_mul_inv, ← sum_mul, binomial, ← expect_sum_comm] at hsum
  have h := expect_le_expect (s := univ) fun w _ ↦ charge_covers A hr hit hn w (encode w)
  rw [expect_const univ_nonempty, expect_add_distrib, ← mul_expect] at h
  linarith [mul_le_mul_of_nonneg_left hsum hr]

private lemma central_square (n : ℕ) :
    (2*n + 1 : ℝ) * (n.centralBinom : ℝ)^2 ≤ ((2:ℝ)^(2*n))^2 := by
  induction n with
  | zero => norm_num [Nat.centralBinom]
  | succ n ih =>
    have e : ((n:ℝ)+1) * (n+1).centralBinom =
        2 * (2*n+1) * n.centralBinom := by exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [Nat.cast_succ, Nat.mul_succ, pow_add]
    apply le_of_mul_le_mul_left _ (show 0 < ((n:ℝ)+1)^2 by positivity)
    calc
      _ = (2*(n+1)+1) * (((n:ℝ)+1) * (n+1).centralBinom)^2 := by ring
      _ ≤ 16 * ((n:ℝ)+1)^2 * ((2*n+1) * (n.centralBinom : ℝ)^2) := by
        rw [e]
        linarith only [show 0 ≤ 4 * (2*(n:ℝ)+1) * (n.centralBinom : ℝ)^2 by positivity]
      _ ≤ 16 * ((n:ℝ)+1)^2 * ((2:ℝ)^(2*n))^2 :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by ring

/-- The largest atom of the fair binomial distribution, in squared form. -/
theorem binomial_square (n j : ℕ) :
    ((n:ℝ)+1) * (n.choose j : ℝ)^2 ≤ ((2:ℝ)^n)^2 := by
  have hj : (n.choose j : ℝ) ≤ n.choose (n/2) := by exact_mod_cast Nat.choose_le_middle j n
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj 2)
    (by positivity : 0 ≤ (n:ℝ)+1)).trans ?_
  obtain ⟨k,rfl|rfl⟩ : ∃ k, n = 2*k ∨ n = 2*k+1 := ⟨n/2, by omega⟩
  · rw [Nat.mul_div_cancel_left _ (by decide)]
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.centralBinom] using central_square k
  · have h := central_square (k+1)
    rw [Nat.centralBinom, Nat.mul_succ, Nat.choose_succ_succ', Nat.choose_symm_half,
      pow_succ (2:ℝ) (2*k+1)] at h
    rw [show (2*k+1)/2 = k by omega]
    push_cast at *
    linarith [sq_nonneg (((2*k+1).choose k : ℕ) : ℝ)]

open Real

/-- The atom exponent resulting from at least `2γL` independent pair orientations. -/
theorem atom_bound {n L : ℕ} {γ : ℝ} (hg : 0 ≤ γ) (hg' : 2*γ ≤ 1)
    (hn : 2 * γ * L ≤ n) (j : ℕ) :
    (n.choose j : ℝ) / 2^n ≤ ((L:ℝ)+1)^(-γ) := by
  have hL : 0 < (L:ℝ)+1 := by positivity
  have hc := strictConcaveOn_log_Ioi.concaveOn.2
    (show (L:ℝ)+1 ∈ Set.Ioi 0 from hL) (show (1:ℝ) ∈ Set.Ioi 0 from zero_lt_one)
    (by positivity : 0 ≤ 2*γ) (sub_nonneg.mpr hg') (by ring)
  simp only [smul_eq_mul, log_one, mul_zero, add_zero, mul_one] at hc
  have hl : ((L:ℝ)+1)^(2*γ) ≤ (n:ℝ)+1 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_rpow hL]
    exact hc.trans (log_le_log (by linarith [show 0 ≤ 2*γ*L by positivity]) (by linarith))
  rw [rpow_neg hL.le, div_le_iff₀ (by positivity), inv_mul_eq_div,
    le_div_iff₀ (by positivity), mul_comm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← rpow_mul_natCast hL.le, Nat.cast_ofNat, mul_comm γ]
  exact (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans (binomial_square n j)

private lemma expose_bits {L : ℕ} (T : Finset (Fin L)) (F : Finset (Fin L) → ℝ) :
    (𝔼 b : Finset (Fin L), F (b ∩ T)) = 𝔼 b ∈ T.powerset, F b := by
  have he : (univ \ T).powerset.Nonempty := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  trans 𝔼 b ∈ T.powerset, 𝔼 _ ∈ (univ \ T).powerset, F b
  · rw [← expect_product']
    refine expect_bij' (fun b _ ↦ (b ∩ T, b \ T)) (fun z _ ↦ z.1 ∪ z.2)
      (fun b _ ↦ mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
        mem_powerset.mpr (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))⟩)
      (fun _ _ ↦ mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro b _
      ext x
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    · rintro ⟨b,c⟩ hz
      obtain ⟨hb,hc⟩ := mem_product.mp hz
      have h := mem_powerset.mp hb
      have h' := mem_powerset.mp hc
      apply Prod.ext <;> ext x <;> simp only [mem_inter, mem_union, mem_sdiff] <;> grind
  · simp [he]

/-- Point-mass estimate for a shifted count of fair orientations on useful pairs. -/
theorem shift_atom {L : ℕ} {γ : ℝ} (hg : 0 ≤ γ) (hg' : 2*γ ≤ 1)
    (T : Finset (Fin L)) (hn : 2 * γ * L ≤ T.card) (shift guess : ℕ) :
    (𝔼 b : Finset (Fin L), if shift + (b ∩ T).card = guess then (1:ℝ) else 0) ≤
      ((L:ℝ)+1)^(-γ) := by
  rw [expose_bits T (fun b ↦ if shift + b.card = guess then (1:ℝ) else 0)]
  refine le_trans ?_ (atom_bound hg hg' hn (guess - shift))
  rw [expect_eq_sum_div_card, card_powerset, Nat.cast_pow, Nat.cast_ofNat,
    sum_boole, ← card_powersetCard, powersetCard_eq_filter]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro b hb
  obtain ⟨ht,h⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨ht,by omega⟩

/-- Select a positive tolerated error fraction for any fixed atom exponent. -/
theorem tolerance {γ : ℝ} (hg : 0 < γ) :
    ∃ q : ℝ, 0 < q ∧ q < 1/4 ∧ binEntropy q < γ * log 2 / 8 := by
  open Filter Topology in
    have h : ∀ᶠ q in 𝓝[>] (0:ℝ), binEntropy q < γ * log 2 / 8 :=
      (binEntropy_continuous.continuousWithinAt.eventually
        (gt_mem_nhds (by rw [binEntropy_zero]; positivity)))
    exact (h.and (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4))).exists.imp
      fun _ he ↦ ⟨he.2.1,he.2.2,he.1⟩

private lemma weight_log {q a u : ℝ} (h0 : 0 < q) (h1 : q < 1/4) (hu : u ≤ q*a) :
    -(a * binEntropy q) ≤ u * log q + (a-u) * log (1-q) := by
  have h := log_le_log h0 (by linarith : q ≤ 1-q)
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_eq_neg]
  linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)]

private lemma small_errors {γ q : ℝ} {L a u d : ℕ}
    (hg : 0 < γ) (hL : 0 < L) (ha : 4 ≤ γ * a)
    (h0 : 0 < q) (h1 : q < 1/4) (he : binEntropy q < γ * log 2 / 8)
    (hu : (u : ℝ) ≤ q*a) (hd : (d : ℝ) ≤ ((L:ℝ)+1)^(γ * a / 4)) :
    (d : ℝ) * (((L:ℝ)+1)^(-γ))^(a-u) ≤ q^u * (1-q)^(a-u) / 2 := by
  have hL' : (2:ℝ) ≤ L+1 := by exact_mod_cast (show 2 ≤ L+1 by omega)
  have hln := log_le_log (by norm_num : (0:ℝ) < 2) hL'
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  have hq : 0 < 1-q := by linarith
  have hu' : (u:ℝ) ≤ a/4 := hu.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) a])
  have hua : u ≤ a := by exact_mod_cast (show (u:ℝ) ≤ a by linarith)
  refine le_trans (mul_le_mul_of_nonneg_right hd (by positivity)) ?_
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_rpow (by positivity), log_pow,
    log_rpow (by positivity), log_div (by positivity) (by norm_num),
    log_mul (by positivity) (by positivity), log_pow, log_pow, Nat.cast_sub hua]
  have he' := mul_le_mul_of_nonneg_left he.le (Nat.cast_nonneg a)
  have hu'' := mul_le_mul_of_nonneg_right hu'
    (mul_nonneg hg.le (hp.le.trans hln))
  linarith only [weight_log h0 h1 hu, he', hu'',
    mul_le_mul_of_nonneg_left hln (mul_nonneg hg.le (Nat.cast_nonneg a)),
    mul_le_mul_of_nonneg_right ha hp.le, hp]

/-- Number of data endpoints after the cut, with a fixed shift from revealed pairs. -/
def hidden {L : ℕ} (useful : G → Finset (Fin L)) (shift : G → ℕ)
    (w : G → Finset (Fin L)) (i : G) : ℕ := shift i + (w i ∩ useful i).card

/-- A decoder can use arbitrary charged advice and the true higher counts.
Even using a different guess at every index, it misses a positive fraction in mean. -/
theorem augmented_index {L : ℕ} {γ q : ℝ} (A : Finset G)
    (useful : G → Finset (Fin L)) (shift : G → ℕ)
    (hg : 0 < γ) (hg' : 2*γ ≤ 1) (hL : 0 < L) (ha : 4 ≤ γ * A.card)
    (hu : ∀ i ∈ A, 2*γ*L ≤ (useful i).card)
    (h0 : 0 < q) (h1 : q < 1/4) (he : binEntropy q < γ * log 2 / 8)
    (hd : (Fintype.card D : ℝ) ≤ ((L:ℝ)+1)^(γ * A.card / 4))
    (guess : D → (G → ℕ) → G → ℕ)
    (dep : ∀ d x y i, (∀ j, i < j → x j = y j) → guess d x i = guess d y i)
    (encode : (G → Finset (Fin L)) → D) :
    q * A.card / 2 ≤ 𝔼 w, ((A.filter fun i ↦ hidden useful shift w i ≠
      guess (encode w) (hidden useful shift w) i).card : ℝ) := by
  let N := hidden useful shift
  let hit := fun d w i ↦ if N w i = guess d (N w) i then (1 : ℝ) else 0
  have hi (d w i j) (hij : i < j) (b) : hit d (update w i b) j = hit d w j := by
    have eq (l) (hl : i < l) : N (update w i b) l = N w l := by
      simp [N, hidden, update_of_ne hl.ne']
    unfold hit
    rw [dep d _ (N w) j (fun l hl ↦ eq l (hij.trans hl)), eq j hij]
  have hatom (d w i) (h : i ∈ A) :
      (𝔼 b, hit d (update w i b) i) ≤ ((L:ℝ)+1)^(-γ) := by
    refine le_trans (le_of_eq ?_) (shift_atom hg.le hg' _ (hu i h) (shift i) (guess d (N w) i))
    refine expect_congr rfl fun b _ ↦ ?_
    unfold hit
    rw [dep d _ (N w) i (fun j hj ↦ by simp [N, hidden, update_of_ne hj.ne'])]
    simp [N, hidden]
  simpa [mistakes, hit, N] using sequential_errors A (by positivity)
    ⟨h0.le,by linarith⟩ (by positivity : 0 ≤ q * A.card)
    hit (fun d w i ↦ by unfold hit; split <;> simp) hi hatom
    (fun U hU h ↦ by rw [card_sdiff_of_subset hU]; exact small_errors hg hL ha h0 h1 he h hd)
    encode

end ProphetSeparation.PolyMemory

module

public import ProphetSeparation.Bellman
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact separation of query continuations

Before the first anchor a fixed rule tests a designated list of data labels.
After it the rule takes every success. Equal selection probabilities within
each class let the comparison retain all multiple-success outcomes.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.PolyMemory

open Finset

variable {n : ℕ} {K : Type*} [Fintype K] [DecidableEq K]

/-- Expected payoff of a rule accepting label `i` with probability `p T i`,
and receiving its fixed positive mark on acceptance. -/
def fixedPay (p : Finset (Fin n) → Fin n → ℝ) (v : Fin n → ℝ) :
    ℕ → Finset (Fin n) → ℝ
  | 0, _ => 0
  | k+1, T => (∑ i ∈ T, (p T i * v i + (1 - p T i) * fixedPay p v k (T.erase i))) / T.card

/-- Counts of the remaining labels by acceptance class. -/
def profile (c : Fin n → K) (T : Finset (Fin n)) (j : K) : ℕ :=
  (T.filter fun i ↦ c i = j).card

private def dropOne (N : K → ℕ) (j : K) : K → ℕ :=
  fun l ↦ if j = l then N l - 1 else N l

omit [Fintype K] in
private lemma drop_profile (c : Fin n → K) {T : Finset (Fin n)} {i : Fin n} (hi : i ∈ T) :
    profile c (T.erase i) = dropOne (profile c T) (c i) := by
  funext j
  unfold profile dropOne
  rw [filter_erase]
  split
  next h => exact card_erase_of_mem (mem_filter.mpr ⟨hi,h⟩)
  next h => rw [erase_eq_of_notMem (by simp [h])]

private lemma sum_profile (c : Fin n → K) (T : Finset (Fin n)) (g : K → ℝ) :
    (∑ i ∈ T, g (c i)) = ∑ j, profile c T j * g j := by
  rw [← sum_fiberwise' T c g]
  simp [profile]

private def chance (a : (K → ℕ) → K → ℝ) : ℕ → (K → ℕ) → K → ℝ
  | 0, _, _ => 0
  | k+1, N, j => (a N j + ∑ l, (dropOne N j l : ℝ) *
      ((1 - a N l) * chance a k (dropOne N l) j)) / (k+1 : ℝ)

private lemma swap_off_diagonal (T : Finset (Fin n)) (F : Fin n → Fin n → ℝ) :
    (∑ i ∈ T, ∑ j ∈ T.erase i, F i j) = ∑ j ∈ T, ∑ i ∈ T.erase j, F i j := by
  simp only [← filter_ne', sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by simp only [ne_comm]

private lemma fixed_linear (a : (K → ℕ) → K → ℝ) (c : Fin n → K) (v : Fin n → ℝ)
    (k : ℕ) (T : Finset (Fin n)) (ht : T.card = k) :
    fixedPay (fun U i ↦ a (profile c U) (c i)) v k T =
      ∑ j ∈ T, chance a k (profile c T) (c j) * v j := by
  induction k generalizing T with
  | zero => simp [fixedPay, chance]
  | succ k ih =>
    rw [fixedPay, sum_add_distrib]
    have h (i) (hi : i ∈ T) := ih (T.erase i) (by rw [card_erase_of_mem hi, ht]; omega)
    have e (i) (hi : i ∈ T) :
        (1 - a (profile c T) (c i)) *
          fixedPay (fun U i ↦ a (profile c U) (c i)) v k (T.erase i) =
          ∑ j ∈ T.erase i, (1 - a (profile c T) (c i)) *
            (chance a k (dropOne (profile c T) (c i)) (c j) * v j) := by
      rw [h i hi, drop_profile c hi, mul_sum]
    rw [sum_congr rfl e, swap_off_diagonal, ← sum_add_distrib, ht, Nat.cast_succ, sum_div]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [chance, ← drop_profile c hj, ← sum_profile c (T.erase j)
      (fun l ↦ (1-a (profile c T) l) * chance a k (dropOne (profile c T) l) (c j)),
      div_mul_eq_mul_div, add_mul, sum_mul]
    simp only [mul_assoc]

/-- Rules using only class counts have a common selection coefficient for each
class. Thus the counts and the mark sums within each class determine the payoff. -/
theorem fixed_symmetry (a : (K → ℕ) → K → ℝ) (c c' : Fin n → K) (v : Fin n → ℝ)
    (T U : Finset (Fin n)) (ht : T.card = U.card) (hc : profile c T = profile c' U)
    (hv : ∀ j, (∑ i ∈ T with c i = j, v i) = ∑ i ∈ U with c' i = j, v i) :
    fixedPay (fun R i ↦ a (profile c R) (c i)) v T.card T =
      fixedPay (fun R i ↦ a (profile c' R) (c' i)) v U.card U := by
  rw [fixed_linear a c v _ T rfl, fixed_linear a c' v _ U rfl, hc, ht,
    ← sum_fiberwise T c, ← sum_fiberwise U c']
  refine sum_congr rfl fun j _ ↦ ?_
  have eq (W : Finset (Fin n)) (b : Fin n → K) :
      (∑ i ∈ W with b i = j, chance a U.card (profile c' U) (b i) * v i) =
        chance a U.card (profile c' U) j * ∑ i ∈ W with b i = j, v i := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]
  rw [eq T c, eq U c', hv j]

private lemma fixed_congr {p p' : Finset (Fin n) → Fin n → ℝ} (v : Fin n → ℝ)
    (k : ℕ) (T : Finset (Fin n))
    (h : ∀ R ⊆ T, ∀ i ∈ R, p R i = p' R i) : fixedPay p v k T = fixedPay p' v k T := by
  induction k generalizing T with
  | zero => rfl
  | succ k ih =>
    rw [fixedPay, fixedPay]
    congr 1
    exact sum_congr rfl fun i hi ↦ by
      rw [h T (Subset.refl _) i hi, ih _ (fun R hr ↦ h R (hr.trans (erase_subset _ _)))]

/-- A query has unit anchors, data with a common success rate, and zero padding. -/
structure Query (n : ℕ) where
  A : Finset (Fin n)
  D : Finset (Fin n)
  disj : Disjoint A D
  p : Fin n → ℝ
  v : Fin n → ℝ
  rate : ℝ
  prob : ∀ i, p i ∈ Set.Icc (0:ℝ) 1
  mark : ∀ i, v i ∈ Set.Icc (0:ℝ) 1
  anchor : ∀ i ∈ A, v i = 1
  data : ∀ i ∈ D, p i = rate
  zero : ∀ i, i ∉ A → i ∉ D → p i = 0 ∧ v i = 0

open scoped BigOperators

variable (Q : Query n)

/-- The chance of at least one unit anchor success. -/
def base (T : Finset (Fin n)) := 1 - ∏ i ∈ T ∩ Q.A, (1-Q.p i)

/-- Expected number of non-anchor successes. -/
def load (T : Finset (Fin n)) := ∑ i ∈ T \ Q.A, Q.p i

/-- Apply the designated list only until the first anchor is seen. -/
def acceptRate (E T : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ Q.A ∨ i ∈ E ∨ ¬ Q.A ⊆ T then Q.p i else 0

/-- The instance agrees with a query on the labels still present. -/
def realizes (I : Instance n) (T : Finset (Fin n)) : Prop :=
  ∀ i ∈ T, ∀ f, (I i).mean f = Q.p i * f (Q.v i) + (1-Q.p i) * f 0

private lemma base_mem (T : Finset (Fin n)) : base Q T ∈ Set.Icc (0:ℝ) 1 := by
  have hn (i) (_ : i ∈ T ∩ Q.A) := sub_nonneg.mpr (Q.prob i).2
  exact ⟨sub_nonneg.mpr (prod_le_one₀ hn (fun i _ ↦ sub_le_self _ (Q.prob i).1)),
    sub_le_self _ (prod_nonneg hn)⟩

private lemma load_nn (T : Finset (Fin n)) : 0 ≤ load Q T :=
  sum_nonneg fun i _ ↦ (Q.prob i).1

private lemma load_mono {U T : Finset (Fin n)} (h : U ⊆ T) : load Q U ≤ load Q T :=
  sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff h (Subset.refl _))
    (fun i _ _ ↦ (Q.prob i).1)

private lemma base_erase {T : Finset (Fin n)} {i : Fin n} (h : i ∉ Q.A) :
    base Q (T.erase i) = base Q T := by
  have e : T.erase i ∩ Q.A = T ∩ Q.A := by ext; simp; grind
  rw [base, base, e]

private lemma load_erase {T : Finset (Fin n)} {i : Fin n} (hi : i ∈ T) (h : i ∉ Q.A) :
    load Q T = Q.p i + load Q (T.erase i) := by
  have e : T.erase i \ Q.A = (T \ Q.A).erase i := by ext; simp; tauto
  rw [load, load, e, add_sum_erase _ Q.p (mem_sdiff.mpr ⟨hi,h⟩)]

private lemma step_bounds {T : Finset (Fin n)} {i : Fin n} (hi : i ∈ T)
    {x : ℝ} (hl : base Q (T.erase i) ≤ x) (hu : x ≤ base Q (T.erase i) + load Q (T.erase i))
    (hx : x ≤ 1) :
    let y := Q.p i * max (Q.v i) x + (1-Q.p i)*x
    base Q T ≤ y ∧ y ≤ base Q T + load Q T ∧ y ≤ 1 := by
  have h0 := (base_mem Q _).1.trans hl
  have hp := (Q.prob i).1
  have hf := sub_nonneg.mpr (Q.prob i).2
  have hmax := mul_le_mul_of_nonneg_left (max_le (Q.mark i).2 hx) hp
  have htop : Q.p i * max (Q.v i) x + (1-Q.p i)*x ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left hx hf]
  by_cases h : i ∈ Q.A
  · have hb : base Q T = Q.p i + (1-Q.p i)*base Q (T.erase i) := by
      have e : T.erase i ∩ Q.A = (T ∩ Q.A).erase i := by ext; simp
      unfold base
      rw [e, ← mul_prod_erase _ (fun j ↦ 1-Q.p j) (mem_inter.mpr ⟨hi,h⟩)]
      ring
    refine ⟨?_,?_,htop⟩
    · rw [Q.anchor i h, max_eq_left hx, hb, mul_one]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hl hf)
    · rw [hb]
      linarith [mul_le_mul_of_nonneg_left hu hf, load_mono Q (erase_subset i T),
        mul_nonneg hp (load_nn Q (T.erase i))]
  · rw [base_erase Q h] at hl hu
    refine ⟨?_,?_,htop⟩
    · linarith [mul_le_mul_of_nonneg_left (le_max_right (Q.v i) x) hp]
    · rw [load_erase Q hi h]
      linarith [mul_nonneg hp h0]

variable {I : Instance n} {T : Finset (Fin n)}

private lemma realize_sub (h : realizes Q I T) {U : Finset (Fin n)} (hu : U ⊆ T) :
    realizes Q I U := fun i hi ↦ h i (hu hi)

private lemma bellman_step (h : realizes Q I T) (k : ℕ) :
    bellman I (k+1) T = 𝔼 i ∈ T,
      (Q.p i * max (Q.v i) (bellman I k (T.erase i)) +
        (1-Q.p i)*bellman I k (T.erase i)) := by
  rw [bellman, nextMean, ← expect_eq_sum_div_card]
  exact expect_congr rfl fun i hi ↦ by rw [h i hi, max_eq_right (bellman_nonneg ..)]

/-- The unrestricted continuation lies between the anchor price and that price
plus the total probability of data successes. -/
theorem continuation_bounds (h : realizes Q I T) (k : ℕ) (ht : T.card = k) :
    base Q T ≤ bellman I k T ∧ bellman I k T ≤ base Q T + load Q T ∧
      bellman I k T ≤ 1 := by
  induction k generalizing T with
  | zero => rw [card_eq_zero.mp ht]; simp [bellman, base, load]
  | succ k ih =>
    rw [bellman_step Q h]
    have ne := card_pos.mp (by omega : 0 < T.card)
    have hs (i) (hi : i ∈ T) := ih (realize_sub Q h (erase_subset i T))
      (by rw [card_erase_of_mem hi, ht]; omega)
    have he (i) (hi : i ∈ T) := step_bounds Q hi (hs i hi).1 (hs i hi).2.1 (hs i hi).2.2
    exact ⟨le_expect ne (fun i hi ↦ (he i hi).1), expect_le ne (fun i hi ↦ (he i hi).2.1),
      expect_le ne (fun i hi ↦ (he i hi).2.2)⟩

private lemma fixed_le (E : Finset (Fin n)) (h : realizes Q I T) (k : ℕ) :
    fixedPay (acceptRate Q E) Q.v k T ≤ bellman I k T := by
  induction k generalizing T with
  | zero => exact le_rfl
  | succ k ih =>
    rw [fixedPay, ← expect_eq_sum_div_card, bellman_step Q h]
    refine expect_le_expect fun i hi ↦ ?_
    have hl := ih (realize_sub Q h (erase_subset i T))
    have hp := (Q.prob i).1
    rw [acceptRate]
    split
    · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) hp)
        (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (Q.prob i).2))
    · linarith [mul_le_mul_of_nonneg_left (le_max_right (Q.v i) (bellman I k (T.erase i))) hp]

/-- Sufficient price inequalities for a designated rule to be optimal. The proper
anchor subsets use a common upper bound on the load of all remaining data. -/
structure Switch (T E : Finset (Fin n)) : Prop where
  eligible : ∀ i ∈ T, i ∈ Q.D → i ∈ E → base Q Q.A + load Q T ≤ Q.v i
  low : ∀ i ∈ T, i ∈ Q.D → i ∉ E → Q.v i ≤ base Q Q.A
  after : ∀ B ⊂ Q.A, ∀ i ∈ T, i ∈ Q.D → base Q B + load Q T ≤ Q.v i

private lemma full_base (h : Q.A ⊆ T) : base Q T = base Q Q.A := by
  rw [base, base, inter_eq_right.mpr h, inter_self]

private lemma takes {U E : Finset (Fin n)} (hs : Switch Q T E) (hu : U ⊆ T)
    {i : Fin n} (hi : i ∈ U) (hd : i ∈ Q.D)
    (he : i ∈ E ∨ ¬ Q.A ⊆ U) : base Q U + load Q U ≤ Q.v i := by
  refine (add_le_add le_rfl (load_mono Q hu)).trans ?_
  by_cases ha : Q.A ⊆ U
  · rw [full_base Q ha]
    exact hs.eligible i (hu hi) hd (he.resolve_right (not_not.mpr ha))
  · have hb : U ∩ Q.A ⊂ Q.A := ⟨inter_subset_right,
      fun h ↦ ha (h.trans inter_subset_left)⟩
    have e : base Q (U ∩ Q.A) = base Q U := by simp [base]
    rw [← e]
    exact hs.after _ hb i (hu hi) hd

/-- The Bellman rule takes just the designated data successes until an anchor has
appeared, then every data success. The identity includes paths with many successes. -/
theorem switch_optimal {E : Finset (Fin n)} (hs : Switch Q T E) (h : realizes Q I T) :
    fixedPay (acceptRate Q E) Q.v T.card T = bellman I T.card T := by
  suffices ∀ k U, U ⊆ T → U.card = k →
      fixedPay (acceptRate Q E) Q.v k U = bellman I k U from this _ _ (Subset.refl _) rfl
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro U hu hk
    rw [fixedPay, ← expect_eq_sum_div_card, bellman_step Q (realize_sub Q h hu)]
    refine expect_congr rfl fun i hi ↦ ?_
    have hsub := (erase_subset i U).trans hu
    have hc : (U.erase i).card = k := by rw [card_erase_of_mem hi, hk]; omega
    rw [ih _ hsub hc, acceptRate]
    obtain ⟨hl,hh,h1⟩ := continuation_bounds Q (realize_sub Q h hsub) k hc
    by_cases ha : i ∈ Q.A
    · rw [ite_eq_left (Or.inl ha), Q.anchor i ha, max_eq_left h1]
    by_cases hd : i ∈ Q.D
    · rw [base_erase Q ha] at hl hh
      split
      next he =>
        have hv := takes Q hs hu hi hd (he.resolve_left ha)
        rw [max_eq_left (hh.trans ((add_le_add le_rfl (load_mono Q (erase_subset i U))).trans hv))]
      next he =>
        push Not at he
        rw [full_base Q he.2.2] at hl
        rw [max_eq_right ((hs.low i (hu hi) hd he.2.1).trans hl)]
        ring
    · simp [show Q.p i = 0 from (Q.zero i ha hd).1]

private def branch (E : Finset (Fin n)) (k : ℕ) (U : Finset (Fin n)) (i : Fin n) :=
  acceptRate Q E U i * Q.v i +
    (1-acceptRate Q E U i) * fixedPay (acceptRate Q E) Q.v k (U.erase i)

private lemma after_anchor {i : Fin n} (ha : i ∈ Q.A) (k : ℕ)
    (U E E' : Finset (Fin n)) : branch Q E k U i = branch Q E' k U i := by
  have e : fixedPay (acceptRate Q E) Q.v k (U.erase i) =
      fixedPay (acceptRate Q E') Q.v k (U.erase i) := by
    apply fixed_congr
    intro R hr j _
    have hn : ¬Q.A ⊆ R := fun hs ↦ notMem_erase i U (hr (hs ha))
    simp [acceptRate,hn]
  rw [branch, branch, e]
  simp [acceptRate,ha]

private lemma switch_gain {i : Fin n} {E : Finset (Fin n)} (hi : i ∈ T) (ha : Q.A ⊆ T)
    (hn : i ∉ Q.A) (he : i ∉ E) (h : realizes Q I T) {k : ℕ} (hk : T.card = k+1) :
    Q.p i * (Q.v i - (base Q Q.A + load Q T)) ≤
      branch Q (insert i E) k T i - branch Q E k T i := by
  have e : fixedPay (acceptRate Q (insert i E)) Q.v k (T.erase i) =
      fixedPay (acceptRate Q E) Q.v k (T.erase i) := by
    apply fixed_congr
    intro R hr j hj
    simp [acceptRate, (mem_erase.mp (hr hj)).1]
  have hs := realize_sub Q h (erase_subset i T)
  have hb := (continuation_bounds Q hs k (by rw [card_erase_of_mem hi, hk]; omega)).2.1
  rw [base_erase Q hn, full_base Q ha] at hb
  have hle := ((fixed_le Q E hs k).trans hb).trans
    (add_le_add le_rfl (load_mono Q (erase_subset i T)))
  rw [branch, branch, e]
  rw [show acceptRate Q (insert i E) T i = Q.p i by simp [acceptRate],
    show acceptRate Q E T i = 0 by simp [acceptRate,hn,he,ha]]
  linarith [mul_le_mul_of_nonneg_left hle (Q.prob i).1]

private lemma weigh_gain {a : Finset (Fin n)} {i : Fin n} (hi : i ∈ T)
    (ha : a ⊆ T) (hn : i ∉ a) (f : Fin n → ℝ) (u : ℝ)
    (hz : ∀ j ∈ a, f j = 0) (hx : ((a.card : ℝ)+1)*u ≤ f i)
    (hy : ∀ j ∈ T, j ≠ i → j ∉ a → u ≤ f j) :
    u ≤ (∑ j ∈ T, f j) / T.card := by
  let b := insert i a
  have hb : b ⊆ T := insert_subset hi ha
  apply (le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩))).mpr
  rw [← sum_sdiff hb]
  have hc : ((T \ b).card : ℝ) = T.card - (a.card + 1 : ℝ) := by
    rw [card_sdiff_of_subset hb, Nat.cast_sub (card_le_card hb)]
    simp [b,hn]
  have he : (∑ j ∈ b, f j) = f i := by
    rw [show b = insert i a from rfl, sum_insert hn, sum_eq_zero hz, add_zero]
  have hl : (∑ _ ∈ T \ b, u) ≤ ∑ j ∈ T \ b, f j := by
    refine sum_le_sum fun j hj ↦ ?_
    obtain ⟨ht,hn'⟩ := mem_sdiff.mp hj
    simp only [b, mem_insert, not_or] at hn'
    exact hy j ht hn'.1 hn'.2
  rw [sum_const, nsmul_eq_mul, hc] at hl
  rw [he]
  linarith

private lemma propagate {E : Finset (Fin n)} {x j : Fin n}
    (hne : j ≠ x) (hj : j ∈ T) (hna : j ∉ Q.A)
    (k : ℕ) {g : ℝ} (hg : 0 ≤ g) (hl : load Q T ≤ 1)
    (ih : g * (1 - load Q (T.erase j)) ≤
      fixedPay (acceptRate Q (insert x E)) Q.v k (T.erase j) -
        fixedPay (acceptRate Q E) Q.v k (T.erase j)) :
    g * (1-load Q T) ≤ branch Q (insert x E) k T j - branch Q E k T j := by
  have he : acceptRate Q (insert x E) T j = acceptRate Q E T j := by
    simp [acceptRate,hne]
  have ha : acceptRate Q E T j ≤ Q.p j := by
    rw [acceptRate]
    split
    · exact le_rfl
    · exact (Q.prob j).1
  rw [branch, branch, he, load_erase Q hj hna]
  have hp := (load_mono Q (erase_subset j T)).trans hl
  linarith only [mul_le_mul_of_nonneg_left ih
      (sub_nonneg.mpr (ha.trans (Q.prob j).2)),
    mul_nonneg hg (mul_nonneg (Q.prob j).1 (load_nn Q (T.erase j))),
    mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg hg (sub_nonneg.mpr hp))]

/-- The gain from one additional eligible data label includes its chance of
preceding every anchor and the cost of earlier successes. -/
theorem designate_one (E : Finset (Fin n)) {x : Fin n} (hx : x ∈ T)
    (ha : Q.A ⊆ T) (hn : x ∉ Q.A) (he : x ∉ E) (h : realizes Q I T)
    {g : ℝ} (hg : 0 ≤ g) (hl : load Q T ≤ 1)
    (hm : ((Q.A.card : ℝ)+1)*g ≤ Q.p x * (Q.v x - (base Q Q.A + load Q T))) :
    g * (1-load Q T) ≤ fixedPay (acceptRate Q (insert x E)) Q.v T.card T -
      fixedPay (acceptRate Q E) Q.v T.card T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr ⟨x,hx⟩)
    rw [hk, fixedPay, fixedPay, ← sub_div, ← sum_sub_distrib]
    refine weigh_gain hx ha hn (fun j ↦ branch Q (insert x E) k T j - branch Q E k T j)
      _ (fun j hj ↦ sub_eq_zero.mpr (after_anchor Q hj ..)) ?_ ?_
    · refine le_trans ?_ (switch_gain Q hx ha hn he h hk)
      rw [← mul_assoc]
      exact (mul_le_of_le_one_right (by positivity) (sub_le_self _ (load_nn Q _))).trans hm
    · intro j hj hne hna
      apply propagate Q hne hj hna k hg hl
      have hs := erase_subset j T
      have hm' := hm.trans (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (add_le_add le_rfl (load_mono Q hs)) _) (Q.prob x).1)
      have hc : (T.erase j).card = k := by rw [card_erase_of_mem hj, hk]; omega
      rw [← hc]
      exact ih _ (erase_ssubset hj) (mem_erase.mpr ⟨hne.symm,hx⟩)
        (subset_erase.mpr ⟨ha,hna⟩) (realize_sub Q h hs) ((load_mono Q hs).trans hl) hm'

/-- Accumulate the gains of designated copies one at a time. -/
theorem designate_many {E F : Finset (Fin n)} (he : E ⊆ F) (hf : F ⊆ T)
    (ha : Q.A ⊆ T) (hn : Disjoint F Q.A) (h : realizes Q I T)
    {g : ℝ} (hg : 0 ≤ g) (hl : load Q T ≤ 1)
    (hm : ∀ x ∈ F \ E,
      ((Q.A.card : ℝ)+1)*g ≤ Q.p x * (Q.v x - (base Q Q.A + load Q T))) :
    (F.card - (E.card : ℝ)) * (g * (1-load Q T)) ≤
      fixedPay (acceptRate Q F) Q.v T.card T - fixedPay (acceptRate Q E) Q.v T.card T := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases eq : F = E
    · simp [eq]
    obtain ⟨x,hx,hxe⟩ := not_subset.mp (fun h ↦ eq (Subset.antisymm h he))
    have hs := erase_subset x F
    have h1 := ih _ (erase_ssubset hx) (subset_erase.mpr ⟨he,hxe⟩)
      (hs.trans hf) (Disjoint.mono_left hs hn)
      (fun i hi ↦ hm i ((sdiff_subset_sdiff hs (Subset.refl E)) hi))
    have h2 := designate_one Q (F.erase x) (hf hx) ha (disjoint_left.mp hn hx)
      (notMem_erase x F) h hg hl (hm x (mem_sdiff.mpr ⟨hx,hxe⟩))
    rw [insert_erase hx] at h2
    have hc : ((F.erase x).card : ℝ) + 1 = F.card := by exact_mod_cast card_erase_add_one hx
    rw [← hc]
    linarith

private abbrev Class (n : ℕ) := Option (Fin n ⊕ Bool)

private def kind (E : Finset (Fin n)) (i : Fin n) : Class n :=
  if i ∈ Q.A then some (.inl i)
  else if i ∈ Q.D then some (.inr (decide (i ∈ E))) else none

private def byClass (N : Class n → ℕ) : Class n → ℝ
  | none => 0
  | some (.inl i) => Q.p i
  | some (.inr b) =>
    if b = true ∨ ¬ ∀ i ∈ Q.A, N (some (.inl i)) ≠ 0 then Q.rate else 0

private lemma anchor_fiber (T E : Finset (Fin n)) (j : Fin n) :
    (T.filter fun i ↦ kind Q E i = some (.inl j)) =
      if j ∈ Q.A ∧ j ∈ T then {j} else ∅ := by
  ext i
  simp only [kind]
  split_ifs <;> simp_all <;> grind

private lemma class_rate (T E : Finset (Fin n)) (i : Fin n) :
    acceptRate Q E T i = byClass Q (profile (kind Q E) T) (kind Q E i) := by
  have e : (∀ j ∈ Q.A, profile (kind Q E) T (some (.inl j)) ≠ 0) ↔ Q.A ⊆ T := by
    simp only [profile, anchor_fiber]
    constructor
    · intro h j hj
      by_contra hn
      simpa [hn] using h j hj
    · intro h j hj
      simp [hj,h hj]
  by_cases ha : i ∈ Q.A
  · simp [acceptRate,kind,ha,byClass]
  by_cases hd : i ∈ Q.D
  · simp [acceptRate,kind,ha,hd,byClass,e,Q.data i hd]
  · simp [acceptRate,kind,ha,hd,byClass,(Q.zero i ha hd).1]

private lemma data_fiber {E : Finset (Fin n)} (he : E ⊆ T ∩ Q.D) (b : Bool) :
    (T.filter fun i ↦ kind Q E i = some (.inr b)) =
      if b then E else (T ∩ Q.D) \ E := by
  ext i
  have hn : i ∈ Q.A → i ∉ Q.D := fun h ↦ disjoint_left.mp Q.disj h
  have hs : i ∈ E → i ∈ T ∩ Q.D := fun h ↦ he h
  rw [mem_filter]
  cases b <;> simp [kind] <;> split_ifs <;> simp_all

private lemma empty_fiber (T E : Finset (Fin n)) :
    (T.filter fun i ↦ kind Q E i = none) = (T \ Q.A) \ (T ∩ Q.D) := by
  ext i
  rw [mem_filter]
  simp [kind]
  split_ifs <;> simp_all

private lemma blank_sum (T : Finset (Fin n)) :
    (∑ i ∈ (T \ Q.A) \ (T ∩ Q.D), Q.v i) = 0 := by
  refine sum_eq_zero fun i hi ↦ ?_
  simp only [mem_sdiff,mem_inter] at hi
  exact (Q.zero i hi.1.2 (fun h ↦ hi.2 ⟨hi.1.1,h⟩)).2

private lemma empty_card (ha : Q.A ⊆ T) :
    ((T \ Q.A) \ (T ∩ Q.D)).card = T.card - Q.A.card - (T ∩ Q.D).card := by
  have hs : T ∩ Q.D ⊆ T \ Q.A := by
    intro i hi
    obtain ⟨ht,hd⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨ht,fun h ↦ disjoint_left.mp Q.disj h hd⟩
  rw [card_sdiff_of_subset hs, card_sdiff_of_subset ha]

/-- Equal data counts and mark sums suffice if the designated lists also agree
in count and mark sum. The remaining labels may have different identities. -/
theorem designated_symmetry {U E F : Finset (Fin n)}
    (ht : T.card = U.card) (hat : Q.A ⊆ T) (hau : Q.A ⊆ U)
    (he : E ⊆ T ∩ Q.D) (hf : F ⊆ U ∩ Q.D)
    (hd : (T ∩ Q.D).card = (U ∩ Q.D).card)
    (hv : (∑ i ∈ T ∩ Q.D, Q.v i) = ∑ i ∈ U ∩ Q.D, Q.v i)
    (hc : E.card = F.card) (hs : (∑ i ∈ E, Q.v i) = ∑ i ∈ F, Q.v i) :
    fixedPay (acceptRate Q E) Q.v T.card T = fixedPay (acceptRate Q F) Q.v U.card U := by
  have ek (B : Finset (Fin n)) : acceptRate Q B =
      fun R i ↦ byClass Q (profile (kind Q B) R) (kind Q B i) :=
    funext fun R ↦ funext fun i ↦ class_rate Q R B i
  rw [ek E, ek F]
  refine fixed_symmetry (byClass Q) (kind Q E) (kind Q F) Q.v T U ht ?_ ?_
  · funext j
    unfold profile
    rcases j with _ | (j | b)
    · rw [empty_fiber, empty_fiber, empty_card Q hat, empty_card Q hau, ht, hd]
    · rw [anchor_fiber, anchor_fiber]
      by_cases h : j ∈ Q.A
      · simp [h,hat h,hau h]
      · simp [h]
    · rw [data_fiber Q he, data_fiber Q hf]
      cases b <;> simp [card_sdiff_of_subset he, card_sdiff_of_subset hf, hc, hd]
  · rintro (_ | (j | b))
    · rw [empty_fiber, empty_fiber, blank_sum, blank_sum]
    · rw [anchor_fiber, anchor_fiber]
      by_cases h : j ∈ Q.A
      · simp [h,hat h,hau h]
      · simp [h]
    · rw [data_fiber Q he, data_fiber Q hf]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← sum_sdiff he] at hv
        rw [← sum_sdiff hf] at hv
        linarith
      · exact hs

/-- Triangular separation. The smaller completion has a matching sublist
inside the larger one. Each extra eligible copy increases the price by at least
forty grid steps when its one-step gain pays the stated margin. -/
theorem triangular {U E F F' : Finset (Fin n)} {h : ℝ}
    (ht : T.card = U.card) (hat : Q.A ⊆ T) (hau : Q.A ⊆ U)
    (he : E ⊆ T ∩ Q.D) (hf : F ⊆ F') (hf' : F' ⊆ U ∩ Q.D)
    (hd : (T ∩ Q.D).card = (U ∩ Q.D).card)
    (hv : (∑ i ∈ T ∩ Q.D, Q.v i) = ∑ i ∈ U ∩ Q.D, Q.v i)
    (hc : E.card = F.card) (hs : (∑ i ∈ E, Q.v i) = ∑ i ∈ F, Q.v i)
    (hT : realizes Q I T) (hU : realizes Q I U)
    (se : Switch Q T E) (sf : Switch Q U F')
    (hh : 0 < h) (hl : load Q U ≤ 1/2)
    (hm : ∀ x ∈ F' \ F, ((Q.A.card : ℝ)+1)*(80*h) ≤
      Q.p x * (Q.v x - (base Q Q.A + load Q U))) :
    bellman I T.card T + (F'.card - (F.card : ℝ)) * (40*h) ≤ bellman I U.card U := by
  rw [← switch_optimal Q se hT, ← switch_optimal Q sf hU,
    designated_symmetry Q ht hat hau he (hf.trans hf') hd hv hc hs, add_comm, ← le_sub_iff_add_le]
  refine le_trans ?_ (designate_many Q hf (hf'.trans inter_subset_left) hau
    (Disjoint.mono_left (hf'.trans inter_subset_right) Q.disj.symm)
    hU (by positivity) (by linarith) hm)
  exact mul_le_mul_of_nonneg_left (by nlinarith)
    (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card hf)))

end ProphetSeparation.PolyMemory

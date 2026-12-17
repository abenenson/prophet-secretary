module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Variance of a uniform sample

The exchange inequality charges a swap to its two endpoints. Conditioning on one
sampled label pays exactly one charge, leaving the rest for induction.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.PolyMemory

open Finset
open scoped BigOperators

variable {α β : Type*}

/-- Variance under the uniform law on a finite set. -/
def varOn (P : Finset α) (f : α → ℝ) : ℝ :=
  𝔼 x ∈ P, (f x - 𝔼 y ∈ P, f y)^2

/-- Variance as second moment minus squared mean. -/
theorem variance_eq (P : Finset α) (hP : P.Nonempty) (f : α → ℝ) :
    varOn P f = (𝔼 x ∈ P, (f x)^2) - (𝔼 x ∈ P, f x)^2 := by
  simp only [varOn, sub_sq, expect_add_distrib, expect_sub_distrib, ← expect_mul,
    ← mul_expect, expect_const hP]
  ring

/-- The square of the mean is bounded by the second moment. -/
theorem sq_expect (P : Finset α) (hP : P.Nonempty) (f : α → ℝ) :
    (𝔼 x ∈ P, f x)^2 ≤ 𝔼 x ∈ P, (f x)^2 := by
  rw [← sub_nonneg, ← variance_eq _ hP]
  exact expect_nonneg fun _ _ ↦ sq_nonneg _

private lemma variance_pair (P : Finset α) (hP : P.Nonempty) (f a : α → ℝ)
    (h : ∀ x ∈ P, ∀ y ∈ P, (f x - f y)^2 ≤ a x + a y) :
    varOn P f ≤ 𝔼 x ∈ P, a x := by
  have hh := expect_le_expect (s := P) fun x hx ↦ expect_le_expect (h x hx)
  simp only [sub_sq, expect_add_distrib, expect_sub_distrib, expect_const hP,
    ← mul_expect, ← expect_mul] at hh
  rw [variance_eq _ hP]
  linarith

private lemma uniform_sigma (P : Finset α) (Q : α → Finset β) (n : ℕ)
    (hn : ∀ x ∈ P, (Q x).card = n) (f : α → β → ℝ) :
    (𝔼 x ∈ P, 𝔼 y ∈ Q x, f x y) =
      𝔼 z ∈ P.sigma Q, f z.1 z.2 := by
  simp only [expect_eq_sum_div_card, card_sigma, sum_sigma]
  rw [sum_congr rfl hn, sum_const, smul_eq_mul, Nat.cast_mul, mul_comm, ← div_div]
  congr 1
  rw [div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun x hx ↦ by rw [hn x hx, div_eq_mul_inv]

variable [DecidableEq α] {P : Finset α} {k : ℕ}

/-- Adjoin the excluded label to obtain a sample one element larger. -/
theorem insert_sample {x : α} {s : Finset α} (hx : x ∈ P)
    (hs : s ∈ (P.erase x).powersetCard k) :
    x ∉ s ∧ insert x s ∈ P.powersetCard (k+1) := by
  obtain ⟨h, e⟩ := mem_powersetCard.mp hs
  have hn : x ∉ s := fun h' ↦ notMem_erase _ _ (h h')
  exact ⟨hn, mem_powersetCard.mpr ⟨insert_subset hx (h.trans (erase_subset _ _)),
    by rw [card_insert_of_notMem hn, e]⟩⟩

/-- A uniform marked sample can be drawn by choosing the mark first or last. -/
theorem marked (P : Finset α) (k : ℕ) (F : Finset α → α → ℝ) :
    (𝔼 x ∈ P, 𝔼 s ∈ (P.erase x).powersetCard k, F (insert x s) x) =
      𝔼 s ∈ P.powersetCard (k+1), 𝔼 x ∈ s, F s x := by
  rw [uniform_sigma _ _ ((P.card - 1).choose k) (fun x hx ↦ by
    rw [card_powersetCard, card_erase_of_mem hx]),
    uniform_sigma _ _ (k+1) (fun s hs ↦ (mem_powersetCard.mp hs).2)]
  refine expect_bij' (fun z _ ↦ ⟨insert z.1 z.2, z.1⟩)
    (fun z _ ↦ ⟨z.2, z.1.erase z.2⟩) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨x,s⟩ hz
    obtain ⟨hx,hs⟩ := mem_sigma.mp hz
    exact mem_sigma.mpr ⟨(insert_sample hx hs).2, mem_insert_self ..⟩
  · rintro ⟨s,x⟩ hz
    obtain ⟨hs,hx⟩ := mem_sigma.mp hz
    obtain ⟨h,e⟩ := mem_powersetCard.mp hs
    exact mem_sigma.mpr ⟨h hx, mem_powersetCard.mpr ⟨erase_subset_erase _ h,
      by rw [card_erase_of_mem hx, e, Nat.add_sub_cancel]⟩⟩
  · rintro ⟨x,s⟩ hz
    obtain ⟨hx,hs⟩ := mem_sigma.mp hz
    simp [erase_insert (insert_sample hx hs).1]
  · rintro ⟨s,x⟩ hz
    simp [insert_erase (mem_sigma.mp hz).2]

/-- Exchange the excluded label from `x` to `y` in a sample avoiding `x`. -/
def move (x y : α) (s : Finset α) :=
  if y ∈ s then insert x (s.erase y) else s

/-- The change of excluded label is inverted by exchanging the labels again. -/
theorem move_mem {x y : α} {s : Finset α} (hx : x ∈ P)
    (hs : s ∈ (P.erase x).powersetCard k) :
    move x y s ∈ (P.erase y).powersetCard k ∧ move y x (move x y s) = s := by
  have hn := (insert_sample hx hs).1
  obtain ⟨h,e⟩ := mem_powersetCard.mp hs
  by_cases hy : y ∈ s
  · have hxy : x ≠ y := by rintro rfl; contradiction
    have hn' : x ∉ s.erase y := fun hh ↦ hn (mem_of_mem_erase hh)
    rw [move, ite_eq_left hy]
    refine ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · exact insert_subset (mem_erase.mpr ⟨hxy,hx⟩)
        (erase_subset_erase _ (h.trans (erase_subset _ _)))
    · rw [card_insert_of_notMem hn', card_erase_add_one hy, e]
    · rw [move, ite_eq_left (mem_insert_self ..), erase_insert hn', insert_erase hy]
  · rw [move, ite_eq_right hy, move, ite_eq_right hn]
    exact ⟨mem_powersetCard.mpr ⟨subset_erase.mpr
      ⟨h.trans (erase_subset _ _), hy⟩, e⟩, rfl⟩

/-- Average with a different excluded label by transporting samples. -/
theorem transport {x y : α} (hx : x ∈ P) (hy : y ∈ P) (f : Finset α → ℝ) :
    (𝔼 s ∈ (P.erase y).powersetCard k, f s) =
      𝔼 s ∈ (P.erase x).powersetCard k, f (move x y s) := by
  symm
  exact expect_bij' (fun s _ ↦ move x y s) (fun s _ ↦ move y x s)
    (fun _ hs ↦ (move_mem hx hs).1) (fun _ hs ↦ (move_mem hy hs).1)
    (fun _ hs ↦ (move_mem hx hs).2) (fun _ hs ↦ (move_mem hy hs).2) (fun _ _ ↦ rfl)

omit [DecidableEq α] in
private lemma variance_tower {γ : Type*} {T : Finset γ}
    (hT : T.Nonempty) (hP : P.Nonempty) (Q : α → Finset β)
    (hQ : ∀ x ∈ P, (Q x).Nonempty) (u : α → β → γ)
    (law : ∀ g : γ → ℝ, (𝔼 x ∈ P, 𝔼 y ∈ Q x, g (u x y)) = 𝔼 z ∈ T, g z)
    (f : γ → ℝ) :
    varOn T f = (𝔼 x ∈ P, varOn (Q x) (fun y ↦ f (u x y))) +
      varOn P (fun x ↦ 𝔼 y ∈ Q x, f (u x y)) := by
  rw [variance_eq _ hT, variance_eq _ hP, law,
    expect_congr rfl (fun x hx ↦ variance_eq _ (hQ x hx) (fun y ↦ f (u x y))),
    expect_sub_distrib, law (fun z ↦ (f z)^2)]
  ring

/-- A feasible positive sample size leaves a nonempty fiber at each mark. -/
theorem fiber_ne (hk : k+1 ≤ P.card) {x : α} (hx : x ∈ P) :
    ((P.erase x).powersetCard k).Nonempty :=
  powersetCard_nonempty.mpr (by rw [card_erase_of_mem hx]; omega)

/-- Draw a uniform sample by choosing one marked label first. -/
theorem first_sample (P : Finset α) (k : ℕ) (f : Finset α → ℝ) :
    (𝔼 x ∈ P, 𝔼 s ∈ (P.erase x).powersetCard k, f (insert x s)) =
      𝔼 s ∈ P.powersetCard (k+1), f s := by
  rw [marked P k (fun s _ ↦ f s)]
  exact expect_congr rfl fun s hs ↦ expect_const
    (card_pos.mp (by rw [(mem_powersetCard.mp hs).2]; omega)) _

variable {f : Finset α → ℝ} {A : Finset α → α → ℝ}

private lemma first_charge (hk : k+1 ≤ P.card)
    (hA : ∀ s ∈ P.powersetCard (k+1), ∀ i ∈ s, 0 ≤ A s i)
    (h : ∀ s ∈ P.powersetCard (k+1), ∀ i ∈ s, ∀ j ∈ P, j ∉ s →
      let r := insert j (s.erase i)
      (f s - f r)^2 ≤ A s i + A r j) :
    varOn P (fun x ↦ 𝔼 s ∈ (P.erase x).powersetCard k, f (insert x s)) ≤
      𝔼 x ∈ P, 𝔼 s ∈ (P.erase x).powersetCard k, A (insert x s) x := by
  apply variance_pair P (card_pos.mp (by omega))
  intro x hx y hy
  rw [transport hx hy (fun s ↦ f (insert y s)),
    transport hx hy (fun s ↦ A (insert y s) y), ← expect_sub_distrib,
    ← expect_add_distrib]
  refine (sq_expect _ (fiber_ne hk hx) _).trans (expect_le_expect ?_)
  intro s hs
  obtain ⟨hn,he⟩ := insert_sample hx hs
  have hp := add_nonneg (hA _ he x (mem_insert_self ..))
    (hA _ (insert_sample hy (move_mem (y := y) hx hs).1).2 y (mem_insert_self ..))
  by_cases hj : y ∈ insert x s
  · have eq : insert y (move x y s) = insert x s := by
      rcases mem_insert.mp hj with rfl | hy'
      · simp [move, hn]
      · rw [move, ite_eq_left hy', insert_comm, insert_erase hy']
    rw [eq, sub_self, zero_pow (by decide)]
    rwa [eq] at hp
  · have hh := h _ he x (mem_insert_self ..) y hy hj
    rw [move, ite_eq_right (show y ∉ s from fun hz ↦ hj (mem_insert_of_mem hz))]
    simpa only [erase_insert hn] using hh

/-- A swap charged at its two endpoints bounds variance by the mean total charge. -/
theorem variance_exchange (hk : k ≤ P.card)
    (hA : ∀ s ∈ P.powersetCard k, ∀ i ∈ s, 0 ≤ A s i)
    (h : ∀ s ∈ P.powersetCard k, ∀ i ∈ s, ∀ j ∈ P, j ∉ s →
      let r := insert j (s.erase i)
      (f s - f r)^2 ≤ A s i + A r j) :
    varOn (P.powersetCard k) f ≤ 𝔼 s ∈ P.powersetCard k, ∑ i ∈ s, A s i := by
  induction k generalizing P f A with
  | zero => simp [powersetCard_zero, varOn]
  | succ k ih =>
    let Q := fun x ↦ (P.erase x).powersetCard k
    have aux (x) (hx : x ∈ P) :
        varOn (Q x) (fun s ↦ f (insert x s)) ≤
          𝔼 s ∈ Q x, ∑ i ∈ s, A (insert x s) i := by
      apply ih (P := P.erase x) (A := fun s ↦ A (insert x s))
        (powersetCard_nonempty.mp (fiber_ne hk hx))
      · exact fun s hs i hi ↦ hA _ (insert_sample hx hs).2 i (mem_insert_of_mem hi)
      intro s hs i hi j hj hn
      have hix := (mem_erase.mp ((mem_powersetCard.mp hs).1 hi)).1
      obtain ⟨hjx,hjP⟩ := mem_erase.mp hj
      have hh := h _ (insert_sample hx hs).2 i (mem_insert_of_mem hi) j hjP
        (by simp [hjx, hn])
      simpa only [erase_insert_of_ne hix.symm, insert_comm j x] using hh
    rw [variance_tower (powersetCard_nonempty.mpr hk) (card_pos.mp (by omega))
      Q (fun _ hx ↦ fiber_ne hk hx) (fun x s ↦ insert x s) (first_sample P k)]
    refine (add_le_add (expect_le_expect aux) (first_charge hk hA h)).trans_eq ?_
    rw [← expect_add_distrib, ← first_sample P k (fun s ↦ ∑ i ∈ s, A s i)]
    refine expect_congr rfl fun x hx ↦ ?_
    rw [← expect_add_distrib]
    exact expect_congr rfl fun s hs ↦ by
      rw [sum_insert (insert_sample hx hs).1, add_comm]

/-- A predictor after a uniform deletion controls variance, even on the top slice. -/
theorem variance_delete (hk : k ≤ P.card) (Y : Finset α → ℝ) :
    varOn (P.powersetCard k) f ≤
      2 * k * 𝔼 s ∈ P.powersetCard k, 𝔼 i ∈ s, (f s - Y (s.erase i))^2 := by
  let A := fun (s : Finset α) i ↦ 2 * (f s - Y (s.erase i))^2
  refine (variance_exchange hk (A := A) (fun _ _ _ _ ↦ by unfold A; positivity) ?_).trans_eq ?_
  · intro s _ i _ j _ hj
    have hn : j ∉ s.erase i := fun h ↦ hj (mem_of_mem_erase h)
    simp only [A, erase_insert hn]
    linarith [sq_nonneg (f s + f (insert j (s.erase i)) - 2 * Y (s.erase i))]
  · rw [mul_expect]
    refine expect_congr rfl fun s hs ↦ ?_
    rw [mul_assoc, ← (mem_powersetCard.mp hs).2, card_mul_expect, mul_sum]

private lemma exchanged {s : Finset α} (hs : s ∈ P.powersetCard k)
    {i j : α} (hi : i ∈ s) (hj : j ∈ P) (hn : j ∉ s) :
    insert j (s.erase i) ∈ P.powersetCard k := by
  obtain ⟨h,e⟩ := mem_powersetCard.mp hs
  refine mem_powersetCard.mpr ⟨insert_subset hj ((erase_subset _ _).trans h), ?_⟩
  rw [card_insert_of_notMem (fun h ↦ hn (mem_of_mem_erase h)), card_erase_add_one hi, e]

/-- Monotonicity under deletion allows squared marginals as charges. -/
theorem variance_marginal (hk : k ≤ P.card)
    (h : ∀ s ∈ P.powersetCard k, ∀ i ∈ s, f (s.erase i) ≤ f s) :
    varOn (P.powersetCard k) f ≤
      𝔼 s ∈ P.powersetCard k, ∑ i ∈ s, (f s - f (s.erase i))^2 := by
  apply variance_exchange hk (A := fun s i ↦ (f s - f (s.erase i))^2)
    (fun _ _ _ _ ↦ sq_nonneg _)
  intro s hs i hi j hj hn
  have e := erase_insert (show j ∉ s.erase i from fun h ↦ hn (mem_of_mem_erase h))
  have h' := h _ (exchanged hs hi hj hn) j (mem_insert_self ..)
  rw [e] at h'
  simp only [e]
  linarith [mul_nonneg (sub_nonneg.mpr (h s hs i hi)) (sub_nonneg.mpr h')]

/-- A self-bounding charge gives variance at most the mean. -/
theorem variance_self_bound (hk : k ≤ P.card)
    (h : ∀ s ∈ P.powersetCard k, ∀ i ∈ s, f (s.erase i) ≤ f s)
    (hb : ∀ s ∈ P.powersetCard k, (∑ i ∈ s, (f s - f (s.erase i))^2) ≤ f s) :
    varOn (P.powersetCard k) f ≤ 𝔼 s ∈ P.powersetCard k, f s :=
  (variance_marginal hk h).trans (expect_le_expect hb)

/-- Discarding one uniform label before sampling preserves the uniform sample law. -/
theorem outside_sample (hk : k < P.card) (f : Finset α → ℝ) :
    (𝔼 x ∈ P, 𝔼 s ∈ (P.erase x).powersetCard k, f s) = 𝔼 s ∈ P.powersetCard k, f s := by
  have eq : (𝔼 s ∈ P.powersetCard k, 𝔼 _ ∈ P \ s, f s) = 𝔼 s ∈ P.powersetCard k, f s := by
    refine expect_congr rfl fun s hs ↦ expect_const (card_pos.mp ?_) _
    obtain ⟨h,e⟩ := mem_powersetCard.mp hs
    rw [card_sdiff_of_subset h, e]
    omega
  rw [← eq, uniform_sigma _ _ ((P.card - 1).choose k) (fun x hx ↦ by
    rw [card_powersetCard, card_erase_of_mem hx]),
    uniform_sigma _ _ (P.card-k) (fun s hs ↦ by
      obtain ⟨h,e⟩ := mem_powersetCard.mp hs
      rw [card_sdiff_of_subset h, e])]
  refine expect_bij' (fun z _ ↦ ⟨z.2,z.1⟩) (fun z _ ↦ ⟨z.2,z.1⟩) ?_ ?_
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · rintro ⟨x,s⟩ hz
    obtain ⟨hx,hs⟩ := mem_sigma.mp hz
    obtain ⟨h,e⟩ := mem_powersetCard.mp hs
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨h.trans (erase_subset _ _), e⟩,
      mem_sdiff.mpr ⟨hx,(insert_sample hx hs).1⟩⟩
  · rintro ⟨s,x⟩ hz
    obtain ⟨hs,hx⟩ := mem_sigma.mp hz
    obtain ⟨h,e⟩ := mem_powersetCard.mp hs
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hx
    exact mem_sigma.mpr ⟨hp,mem_powersetCard.mpr ⟨subset_erase.mpr ⟨h,hn⟩, e⟩⟩

omit [DecidableEq α] in
private lemma negative_covariance (hP : P.Nonempty) (a g : α → ℝ)
    (h : ∀ x ∈ P, ∀ y ∈ P, a y ≤ a x → g x ≤ g y) :
    (𝔼 x ∈ P, a x * g x) ≤ (𝔼 x ∈ P, a x) * 𝔼 x ∈ P, g x := by
  have aux (x) (hx : x ∈ P) (y) (hy : y ∈ P) :
      a x * g x + a y * g y ≤ a x * g y + a y * g x := by
    rcases le_total (a y) (a x) with he | he
    · linarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (h x hx y hy he))]
    · linarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (h y hy x hx he))]
  have hh := expect_le_expect (s := P) fun x hx ↦ expect_le_expect (aux x hx)
  simp only [expect_add_distrib, expect_const hP, ← mul_expect, ← expect_mul] at hh
  linarith

/-- Maclaurin's product-mean bound for a uniform sample without replacement. -/
theorem expect_prod_le_pow (hk : k ≤ P.card) {a : α → ℝ} (ha : ∀ i ∈ P, 0 ≤ a i) :
    (𝔼 s ∈ P.powersetCard k, ∏ i ∈ s, a i) ≤ (𝔼 i ∈ P, a i)^k := by
  induction k with
  | zero => simp [powersetCard_zero]
  | succ k ih =>
    let g := fun x ↦ 𝔼 s ∈ (P.erase x).powersetCard k, ∏ i ∈ s, a i
    have hg (x) (hx : x ∈ P) (y) (hy : y ∈ P) (hle : a y ≤ a x) : g x ≤ g y := by
      unfold g
      rw [transport hx hy]
      refine expect_le_expect fun s hs ↦ ?_
      unfold move
      split
      next hj =>
        rw [prod_insert (show x ∉ s.erase y from
          fun h ↦ (insert_sample hx hs).1 (mem_of_mem_erase h)),
          ← mul_prod_erase s a hj]
        exact mul_le_mul_of_nonneg_right hle (prod_nonneg fun i hi ↦
          ha i (mem_of_mem_erase ((mem_powersetCard.mp hs).1 (mem_of_mem_erase hi))))
      next => exact le_rfl
    rw [← first_sample P k, pow_succ']
    refine le_trans ?_ ((negative_covariance (card_pos.mp (by omega)) a g hg).trans ?_)
    · refine expect_le_expect fun x hx ↦ ?_
      unfold g
      rw [mul_expect]
      exact expect_le_expect fun s hs ↦ le_of_eq (prod_insert (insert_sample hx hs).1)
    · unfold g
      rw [outside_sample hk]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (expect_nonneg ha)

/-- Lower bound on the probability of at least one independent success. -/
theorem success_lower {p : α → ℝ} (hp : ∀ i ∈ P, p i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i ∈ P, p i) / (1 + ∑ i ∈ P, p i) ≤ 1 - ∏ i ∈ P, (1-p i) := by
  have bound : (1 + ∑ i ∈ P, p i) * (∏ i ∈ P, (1-p i)) ≤ 1 := by
    induction P using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      have hs : ∀ i ∈ s, p i ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦ hp i (mem_insert_of_mem hi)
      have hx' := (hp x (mem_insert_self ..)).1
      have hy : 0 ≤ ∑ i ∈ s, p i := sum_nonneg fun i hi ↦ (hs i hi).1
      rw [sum_insert hx, prod_insert hx, ← mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_right ?_
        (prod_nonneg fun i hi ↦ sub_nonneg.mpr (hs i hi).2)) (ih hs)
      linarith [mul_nonneg hx' (add_nonneg hx' hy)]
  have hy : 0 ≤ ∑ i ∈ P, p i := sum_nonneg fun i hi ↦ (hp i hi).1
  apply (div_le_iff₀ (by positivity : 0 < 1 + ∑ i ∈ P, p i)).mpr
  linarith

section Product

open Function (update update_self update_of_ne update_comm update_idem)
open Fintype (piFinset mem_piFinset piFinset_nonempty)

variable {G : Type*} [Fintype G] [DecidableEq G] {Q : G → Finset β}

private lemma update_mem {s : G → β} (hs : s ∈ piFinset Q) {g : G} {u : β}
    (hu : u ∈ Q g) : update s g u ∈ piFinset Q := by
  refine mem_piFinset.mpr fun j ↦ ?_
  by_cases e : j = g
  · subst j
    rwa [update_self]
  · rw [update_of_ne e]
    exact mem_piFinset.mp hs j

private lemma resample (g : G) (hg : (Q g).Nonempty) (f : (G → β) → ℝ) :
    (𝔼 u ∈ Q g, 𝔼 s ∈ piFinset Q, f (update s g u)) = 𝔼 s ∈ piFinset Q, f s := by
  let e := fun z : β × (G → β) ↦ (z.2 g, update z.2 g z.1)
  have he : ∀ z ∈ Q g ×ˢ piFinset Q, e z ∈ Q g ×ˢ piFinset Q := by
    intro z hz
    obtain ⟨hu,hs⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨mem_piFinset.mp hs g, update_mem hs hu⟩
  have inv (z) : e (e z) = z := by simp [e, update_idem]
  trans 𝔼 _ ∈ Q g, 𝔼 s ∈ piFinset Q, f s
  · rw [← expect_product', ← expect_product']
    exact expect_bij' (fun z _ ↦ e z) (fun z _ ↦ e z) he he
      (fun z _ ↦ inv z) (fun z _ ↦ inv z) (fun _ _ ↦ rfl)
  · exact expect_const hg _

omit [DecidableEq α] in
private lemma var_mean (T : Finset α) (U : Finset β) (hU : U.Nonempty) (f : α → β → ℝ) :
    varOn T (fun x ↦ 𝔼 y ∈ U, f x y) ≤ 𝔼 y ∈ U, varOn T (fun x ↦ f x y) := by
  unfold varOn
  rw [expect_comm U T, expect_comm T U]
  refine expect_le_expect fun x _ ↦ ?_
  rw [← expect_sub_distrib]
  exact sq_expect U hU _

private lemma tensor (hq : ∀ g, (Q g).Nonempty) (B : Finset G)
    (F : (G → β) → ℝ) (C : (G → β) → G → ℝ)
    (dep : ∀ s t, (∀ j ∈ B, s j = t j) → F s = F t)
    (bound : ∀ g ∈ B, ∀ s ∈ piFinset Q,
      varOn (Q g) (fun u ↦ F (update s g u)) ≤ 𝔼 u ∈ Q g, C (update s g u) g) :
    varOn (piFinset Q) F ≤ 𝔼 s ∈ piFinset Q, ∑ g ∈ B, C s g := by
  have ne := piFinset_nonempty.mpr hq
  induction B using Finset.induction_on generalizing F C with
  | empty =>
    obtain ⟨t,_⟩ := piFinset_nonempty.mpr hq
    have e : F = fun _ ↦ F t := funext fun s ↦ dep s t (by simp)
    rw [e]
    simp [varOn, expect_const ne]
  | @insert g B hg ih =>
    have aux (u) (hu : u ∈ Q g) :
        varOn (piFinset Q) (fun s ↦ F (update s g u)) ≤
          𝔼 s ∈ piFinset Q, ∑ j ∈ B, C (update s g u) j := by
      refine ih _ (fun s ↦ C (update s g u)) ?_ ?_
      · intro s t h
        apply dep
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · simp
        · have e : j ≠ g := by rintro rfl; contradiction
          rw [update_of_ne e, update_of_ne e, h j hj]
      intro j hj s hs
      have e : j ≠ g := by rintro rfl; contradiction
      simp only [update_comm e]
      exact bound j (mem_insert_of_mem hj) _ (update_mem hs hu)
    rw [variance_tower ne (hq g) (fun _ ↦ piFinset Q) (fun _ _ ↦ ne)
      (fun u s ↦ update s g u) (resample g (hq g))]
    refine (add_le_add (expect_le_expect aux)
      ((var_mean _ _ ne (fun u s ↦ F (update s g u))).trans
        (expect_le_expect (bound g (mem_insert_self ..))))).trans_eq ?_
    rw [resample g (hq g) (fun s ↦ ∑ j ∈ B, C s j), expect_comm,
      resample g (hq g) (fun s ↦ C s g), ← expect_add_distrib]
    exact expect_congr rfl fun s _ ↦ by rw [sum_insert hg, add_comm]

/-- Mean of a sample sum under uniform sampling without replacement. -/
theorem expect_sample_sum (hk : k ≤ P.card) (a : α → ℝ) :
    (𝔼 s ∈ P.powersetCard k, ∑ i ∈ s, a i) = k * 𝔼 i ∈ P, a i := by
  cases k with
  | zero => simp [powersetCard_zero]
  | succ k =>
    have e := marked P k (fun _ i ↦ a i)
    have e' : (𝔼 x ∈ P, 𝔼 _ ∈ (P.erase x).powersetCard k, a x) = 𝔼 x ∈ P, a x :=
      expect_congr rfl fun _ hx ↦ expect_const (fiber_ne hk hx) _
    rw [← e', e, mul_expect]
    exact expect_congr rfl fun s hs ↦ by
      rw [← (mem_powersetCard.mp hs).2, card_mul_expect]

variable {P : G → Finset α} {k : G → ℕ}

/-- The exchange bound on independent samples of prescribed sizes in each group. -/
theorem variance_groups {f : (G → Finset α) → ℝ} {A : (G → Finset α) → G → α → ℝ}
    (hk : ∀ g, k g ≤ (P g).card)
    (hA : ∀ s ∈ piFinset (fun g ↦ (P g).powersetCard (k g)), ∀ g, ∀ i ∈ s g, 0 ≤ A s g i)
    (h : ∀ s ∈ piFinset (fun g ↦ (P g).powersetCard (k g)), ∀ g, ∀ i ∈ s g,
      ∀ j ∈ P g, j ∉ s g →
      let r := update s g (insert j ((s g).erase i))
      (f s - f r)^2 ≤ A s g i + A r g j) :
    varOn (piFinset (fun g ↦ (P g).powersetCard (k g))) f ≤
      𝔼 s ∈ piFinset (fun g ↦ (P g).powersetCard (k g)), ∑ g, ∑ i ∈ s g, A s g i := by
  refine tensor (fun g ↦ powersetCard_nonempty.mpr (hk g)) univ f
    (fun s g ↦ ∑ i ∈ s g, A s g i)
    (fun s t he ↦ congrArg f (funext fun i ↦ he i (mem_univ i))) ?_
  intro g _ s hs
  simp only [update_self]
  apply variance_exchange (hk g) (A := fun t ↦ A (update s g t) g)
  · intro t ht i hi
    exact hA _ (update_mem hs ht) g i (by rwa [update_self])
  · intro t ht i hi j hj hn
    simpa only [update_self, update_idem] using
      h _ (update_mem hs ht) g i (by rwa [update_self]) j hj (by rwa [update_self])

private lemma gain_swap (a : G → α → ℝ) (s : G → Finset α)
    {g : G} {i j : α} (hi : i ∈ s g) (hj : j ∉ s g) :
    let r := update s g (insert j ((s g).erase i))
    (∑ l, ∑ x ∈ s l, a l x) - (∑ l, ∑ x ∈ r l, a l x) = a g i - a g j := by
  dsimp only
  rw [← sum_sub_distrib, sum_eq_single g]
  · rw [update_self, sum_insert (fun h ↦ hj (mem_of_mem_erase h)),
      ← add_sum_erase (s g) (a g) hi]
    ring
  · exact fun l _ hl ↦ by rw [update_of_ne hl, sub_self]
  · simp

/-- Variance of sampled nonnegative gains of within-group range at most `τ`. -/
theorem variance_gains {a : G → α → ℝ} {τ : ℝ} (hk : ∀ g, k g ≤ (P g).card)
    (hg : ∀ g, ∀ i ∈ P g, 0 ≤ a g i)
    (hr : ∀ g, ∀ i ∈ P g, ∀ j ∈ P g, a g i - a g j ≤ τ) (ht : 0 ≤ τ) :
    varOn (piFinset (fun g ↦ (P g).powersetCard (k g))) (fun s ↦ ∑ g, ∑ i ∈ s g, a g i) ≤
      ∑ g, (k g : ℝ) * τ * 𝔼 i ∈ P g, a g i := by
  refine (variance_groups (A := fun _ g i ↦ τ * a g i) hk ?_ ?_).trans_eq ?_
  · intro s hs g i hi
    exact mul_nonneg ht (hg g i ((mem_powersetCard.mp (mem_piFinset.mp hs g)).1 hi))
  · intro s hs g i hi j hj hn
    have hp := (mem_powersetCard.mp (mem_piFinset.mp hs g)).1 hi
    dsimp only
    rw [gain_swap a s hi hn]
    linarith [mul_nonneg (hg g i hp) (sub_nonneg.mpr (hr g i hp j hj)),
      mul_nonneg (hg g j hj) (sub_nonneg.mpr (hr g j hj i hp))]
  · rw [expect_sum_comm]
    refine sum_congr rfl fun g _ ↦ ?_
    have he := fun l ↦ powersetCard_nonempty.mpr (hk l)
    rw [← resample g (he g) (fun s ↦ ∑ i ∈ s g, τ * a g i)]
    simp only [update_self, expect_const (piFinset_nonempty.mpr he),
      expect_sample_sum (hk g), ← mul_expect, mul_assoc]

end Product

end ProphetSeparation.PolyMemory

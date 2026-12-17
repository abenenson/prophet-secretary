module

public import ProphetSeparation.PolyMemory.Indexing
public import Mathlib.Data.List.Permutation
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tagged cuts in uniform arrival orders

The theorem `tagged_cut` transfers a score bound for shared prefixes and query-specific
continuations to the uniform distribution on `orders`. We keep unnormalized counts until
the final division by the number of orders.

* `pack` counts disjoint families of orders. It applies both to a fixed cut rank and
  to the split at the probe, whose rank can vary.
* `Layout.lower` restricts to queries with every preceding anchor untagged.
  Of the remaining labels, `B` precedes the probe and `T ⊆ B` is tagged.
* `abundant` counts useful pairs by inserting two endpoints. It uses only their marginals.
* `mix_avg` flips orientations without changing the average. The order choices in
  `select_orders` respect exactly which parts of the order can depend on the query
  and which can depend on the orientations.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.PolyMemory

open Finset
open scoped BigOperators

/-- Every arrival order of the labels in `T`, once each. -/
def orders {n : ℕ} (T : Finset (Fin n)) : Finset (List (Fin n)) :=
  T.toList.permutations.toFinset

variable {n : ℕ}

/-- An order enumerates exactly the prescribed labels without repetition. -/
theorem mem_orders {T : Finset (Fin n)} {l : List (Fin n)} :
    l ∈ orders T ↔ l.Nodup ∧ l.toFinset = T := by
  rw [orders, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    refine ⟨h.nodup_iff.mpr T.nodup_toList, ?_⟩
    ext x
    simp [h.mem_iff]
  · rintro ⟨hd, rfl⟩
    exact (List.perm_ext_iff_of_nodup hd (nodup_toList _)).mpr (by simp)

/-- Number of arrival orders. -/
theorem card_orders (T : Finset (Fin n)) : (orders T).card = T.card.factorial := by
  rw [orders, List.toFinset_card_of_nodup (List.nodup_permutations _ T.nodup_toList),
    List.length_permutations, length_toList]

end ProphetSeparation.PolyMemory
end

noncomputable section
namespace ProphetSeparation.PolyMemory

open Finset
open scoped BigOperators

variable {n : ℕ}

private abbrev Labels (n : ℕ) := Finset (Fin n)
private abbrev Row (n : ℕ) := List (Fin n)
private abbrev fac (k : ℕ) : ℝ := k.factorial

private lemma len {T : Labels n} {l : Row n} (h : l ∈ orders T) : l.length = T.card := by
  obtain ⟨hd, rfl⟩ := mem_orders.mp h
  exact (List.toFinset_card_of_nodup hd).symm

private lemma join {X Y : Labels n} {x y : Row n}
    (hx : x ∈ orders X) (hy : y ∈ orders Y) (hd : Disjoint X Y) :
    x ++ y ∈ orders (X ∪ Y) := by
  obtain ⟨dx, rfl⟩ := mem_orders.mp hx
  obtain ⟨dy, rfl⟩ := mem_orders.mp hy
  exact mem_orders.mpr ⟨dx.append dy (fun _ ha hb ↦
    disjoint_left.mp hd (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)), by simp⟩

private lemma pack {ι : Type} (s : Finset ι) (X Y : ι → Labels n)
    (d : Row n) (U : Labels n) (f : Row n → ℝ) (hf : ∀ l ∈ orders U, 0 ≤ f l)
    (valid : ∀ i ∈ s, ∀ x ∈ orders (X i), ∀ y ∈ orders (Y i),
      x ++ (d ++ y) ∈ orders U)
    (size : ∀ i ∈ s, ∀ x ∈ orders (X i), ∀ y ∈ orders (Y i),
      ∀ j ∈ s, ∀ u ∈ orders (X j), ∀ v ∈ orders (Y j),
      x ++ (d ++ y) = u ++ (d ++ v) → x.length = u.length)
    (inj : Set.InjOn X s) :
    (∑ i ∈ s, fac (X i).card * fac (Y i).card *
      𝔼 x ∈ orders (X i), 𝔼 y ∈ orders (Y i), f (x ++ (d ++ y))) ≤ ∑ l ∈ orders U, f l := by
  let Z := s.sigma fun i ↦ orders (X i) ×ˢ orders (Y i)
  let g : (Σ _ : ι, Row n × Row n) → Row n := fun z ↦ z.2.1 ++ (d ++ z.2.2)
  have hg : Set.InjOn g Z := by
    rintro ⟨i,x,y⟩ hi₀ ⟨j,u,v⟩ hj₀ e
    obtain ⟨hi,hx,hy⟩ := (show i ∈ s ∧ x ∈ orders (X i) ∧ y ∈ orders (Y i) by
      simpa [Z] using hi₀)
    obtain ⟨hj,hu,hv⟩ := (show j ∈ s ∧ u ∈ orders (X j) ∧ v ∈ orders (Y j) by
      simpa [Z] using hj₀)
    obtain ⟨rfl, he⟩ := List.append_inj (show x ++ (d ++ y) = u ++ (d ++ v) from e)
      (size i hi x hx y hy j hj u hu v hv e)
    have := inj hi hj ((mem_orders.mp hx).2.symm.trans (mem_orders.mp hu).2)
    subst j
    rw [List.append_cancel_left he]
  have sub : Z.image g ⊆ orders U := by
    intro l hl
    obtain ⟨⟨i,x,y⟩,hi,rfl⟩ := mem_image.mp hl
    simp only [Z, mem_sigma, mem_product] at hi
    exact valid i hi.1 x hi.2.1 y hi.2.2
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun l h _ ↦ hf l h))
  rw [sum_image hg, sum_sigma]
  apply le_of_eq
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_product, mul_comm (fac _), mul_assoc, fac, fac, ← card_orders, ← card_orders,
    card_mul_expect, mul_sum]
  exact sum_congr rfl fun x _ ↦ card_mul_expect _ _

private def coin (a : ℝ) (B T : Labels n) := a ^ T.card * (1-a) ^ (B \ T).card

private lemma total_coin (a : ℝ) (B : Labels n) :
    ∑ T ∈ B.powerset, coin a B T = 1 := by
  simpa [coin] using (prod_add (fun _ ↦ a) (fun _ ↦ 1-a) B).symm

private lemma fac_pos (k : ℕ) : 0 < fac k := by
  exact_mod_cast Nat.factorial_pos k

private lemma tags {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) (B : Labels n)
    (f : Row n → ℝ) (hf : ∀ l ∈ orders B, 0 ≤ f l) :
    (∑ T ∈ B.powerset, coin a B T *
      𝔼 x ∈ orders T, 𝔼 y ∈ orders (B \ T), f (x ++ y)) ≤ 𝔼 l ∈ orders B, f l := by
  conv_rhs => rw [← one_mul (𝔼 l ∈ orders B, f l), ← total_coin a B, sum_mul]
  rw [sum_powerset, sum_powerset]
  refine sum_le_sum fun k hk ↦ ?_
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  have h := pack (B.powersetCard k) id (fun T ↦ B \ T) [] B f hf
    (fun T ht x hx y hy ↦ by
      simpa [union_sdiff_of_subset (mem_powersetCard.mp ht).1] using
        join hx hy disjoint_sdiff_self_right)
    (fun _ ht _ hx _ _ _ hu _ hv _ _ _ ↦
      (len hx).trans ((mem_powersetCard.mp ht).2.trans
        ((mem_powersetCard.mp hu).2.symm.trans (len hv).symm)))
    (fun _ _ _ _ e ↦ e)
  have hs : ∀ T ∈ B.powersetCard k, (B \ T).card = B.card - k := fun T hT ↦ by
    rw [card_sdiff_of_subset (mem_powersetCard.mp hT).1, (mem_powersetCard.mp hT).2]
  have he : ∀ T ∈ B.powersetCard k, T.card = k := fun _ hT ↦ (mem_powersetCard.mp hT).2
  have hcoin : ∀ T ∈ B.powersetCard k, coin a B T = a^k * (1-a)^(B.card-k) :=
    fun T hT ↦ by rw [coin, hs T hT, he T hT]
  simp only [id_eq, List.nil_append] at h
  simp +contextual only [he, hs] at h
  have hfac : (B.card.choose k : ℝ) * fac k * fac (B.card-k) = fac B.card := by
    unfold fac
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  have hsum := card_mul_expect (orders B) f
  rw [card_orders] at hsum
  rw [← hsum, show (B.card.factorial : ℝ) = _ from hfac.symm, ← mul_sum] at h
  simp +contextual only [hcoin]
  rw [← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul, card_powersetCard]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg ha.le _) (pow_nonneg (by linarith) _))
  apply le_of_mul_le_mul_left _ (mul_pos (fac_pos k) (fac_pos (B.card-k)))
  exact h.trans_eq (by ring)

variable {m t L : ℕ}

private structure Layout (n m t : ℕ) where
  p : Fin n
  A : Labels n
  ha : A.card = 2*t
  hp : p ∉ A
  W : Fin m → Labels n
  hw : ∀ i, W i ∈ A.powersetCard t
  inj : Function.Injective W

-- Two sets of t anchors flank the probe. All orders within each side are allowed.
private def mass (t : ℕ) (R B : Labels n) :=
  fac (t+B.card) * fac (t+(R \ B).card)

private def avg (a : ℝ) (t : ℕ) (R : Labels n) (f : Labels n → Labels n → ℝ) :=
  ∑ B ∈ R.powerset, mass t R B * ∑ T ∈ B.powerset, coin a B T * f B T

namespace Layout

variable (D : Layout n m t)

private def R := (insert D.p D.A)ᶜ
private def left (B : Labels n) (i : Fin m) := B ∪ (D.A \ D.W i)
private def right (B : Labels n) (i : Fin m) := (D.R \ B) ∪ D.W i

private lemma sub (i : Fin m) : D.W i ⊆ D.A := (mem_powersetCard.mp (D.hw i)).1

private lemma partition {B : Labels n} (h : B ⊆ D.R) (i : Fin m) :
    Disjoint (D.left B i) (insert D.p (D.right B i)) ∧
    D.p ∉ D.right B i ∧ D.left B i ∪ insert D.p (D.right B i) = univ ∧
    D.right B i ∩ D.A = D.W i := by
  have := D.hp
  have := D.sub i
  simp only [left, right, R, subset_iff, disjoint_left, Finset.ext_iff, mem_union, mem_insert,
    mem_sdiff, mem_compl, mem_inter, mem_univ] at *
  grind

private lemma probe {B : Labels n} (h : B ⊆ D.R) (i : Fin m)
    {x y : Row n} (hx : x ∈ orders (D.left B i)) (hy : y ∈ orders (D.right B i)) :
    x ++ (D.p :: y) ∈ orders univ := by
  obtain ⟨hd, hp, he, _⟩ := D.partition h i
  rw [← he]
  apply join hx _ hd
  obtain ⟨dy, ey⟩ := mem_orders.mp hy
  rw [← ey, List.mem_toFinset] at hp
  exact mem_orders.mpr ⟨List.nodup_cons.mpr ⟨hp,dy⟩, by simp [ey]⟩

private lemma split {B T : Labels n} (h : B ⊆ D.R) (ht : T ⊆ B) (i : Fin m)
    {x y : Row n} (hx : x ∈ orders T) (hy : y ∈ orders (D.left (B \ T) i)) :
    x ++ y ∈ orders (D.left B i) := by
  have e : D.left B i = T ∪ D.left (B \ T) i := by
    rw [left, left, ← union_assoc, union_sdiff_of_subset ht]
  rw [e]
  apply join hx hy
  simp only [R, left, subset_iff, disjoint_left, mem_union, mem_sdiff, mem_compl, mem_insert] at *
  grind

private lemma unpack (f : Row n → ℝ) (hf : ∀ l ∈ orders univ, 0 ≤ f l) :
    (∑ B ∈ D.R.powerset, ∑ i,
      fac (D.left B i).card * fac (D.right B i).card *
      𝔼 x ∈ orders (D.left B i), 𝔼 y ∈ orders (D.right B i), f (x ++ (D.p :: y))) ≤
    ∑ l ∈ orders univ, f l := by
  rw [← sum_product']
  apply pack (D.R.powerset ×ˢ univ) (fun z ↦ D.left z.1 z.2)
    (fun z ↦ D.right z.1 z.2) [D.p] univ f hf
  · exact fun z hz _ hx _ hy ↦ D.probe (mem_powerset.mp (mem_product.mp hz).1) z.2 hx hy
  · have pos (z : Labels n × Fin m) (hz : z ∈ D.R.powerset ×ˢ univ)
        (x : Row n) (hx : x ∈ orders (D.left z.1 z.2)) (y : Row n) :
        (x ++ ([D.p] ++ y)).idxOf D.p = x.length := by
      have hp : D.p ∉ x := by
        rw [← List.mem_toFinset, (mem_orders.mp hx).2]
        exact fun h ↦ disjoint_left.mp
          (D.partition (mem_powerset.mp (mem_product.mp hz).1) z.2).1 h (mem_insert_self ..)
      simp [List.idxOf_append_of_notMem hp]
    intro i hi x hx y _ j hj u hu v _ e
    rw [← pos i hi x hx y, ← pos j hj u hu v, e]
  · rintro ⟨B,i⟩ hb ⟨C,j⟩ hc e
    have b := mem_powerset.mp (mem_product.mp hb).1
    have c := mem_powerset.mp (mem_product.mp hc).1
    change D.left B i = D.left C j at e
    have eq (S : Labels n) (hs : S ⊆ D.R) (k : Fin m) :
        D.left S k ∩ D.R = S ∧ D.A \ D.left S k = D.W k := by
      have := D.sub k
      simp only [left, R, subset_iff, Finset.ext_iff, mem_union, mem_inter, mem_sdiff,
        mem_insert, mem_compl] at *
      grind
    exact Prod.ext ((eq B b i).1.symm.trans (e ▸ (eq C c j).1))
      (D.inj ((eq B b i).2.symm.trans (e ▸ (eq C c j).2)))

private def pay (f : Row n → ℝ) (B T : Labels n) :=
  ∑ i, 𝔼 x ∈ orders T, 𝔼 y ∈ orders (D.left (B \ T) i),
    𝔼 z ∈ orders (D.right B i), f (x ++ y ++ (D.p :: z))

private lemma left_card {B : Labels n} (h : B ⊆ D.R) (i : Fin m) :
    (D.left B i).card = t + B.card := by
  have hd : Disjoint B (D.A \ D.W i) := by
    simp only [R, subset_iff, disjoint_left, mem_sdiff, mem_compl, mem_insert] at *
    grind
  rw [left, card_union_of_disjoint hd, card_sdiff_of_subset (D.sub i),
    (mem_powersetCard.mp (D.hw i)).2, D.ha]
  omega

private lemma right_card {B : Labels n} (_h : B ⊆ D.R) (i : Fin m) :
    (D.right B i).card = t + (D.R \ B).card := by
  have hd : Disjoint (D.R \ B) (D.W i) := by
    have := D.sub i
    simp only [R, subset_iff, disjoint_left, mem_sdiff, mem_compl, mem_insert] at *
    grind
  rw [right, card_union_of_disjoint hd, (mem_powersetCard.mp (D.hw i)).2, add_comm]

private lemma lower {a : ℝ} (ha : 0 < a) (hb : a ≤ 1)
    (f : Row n → ℝ) (hf : ∀ l ∈ orders univ, 0 ≤ f l) :
    (1-a)^t * avg a t D.R (D.pay f) ≤ ∑ l ∈ orders univ, f l := by
  apply le_trans _ (D.unpack f hf)
  unfold avg pay
  rw [mul_sum]
  refine sum_le_sum fun B hB ↦ ?_
  have h := mem_powerset.mp hB
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ ↦ ?_
  let g := fun x : Row n ↦ 𝔼 y ∈ orders (D.right B i), f (x ++ (D.p :: y))
  have hg : ∀ l ∈ orders (D.left B i), 0 ≤ g l := fun _ hx ↦
    expect_nonneg fun _ hy ↦ hf _ (D.probe h i hx hy)
  rw [D.left_card h i, D.right_card h i]
  apply le_trans _ (mul_le_mul_of_nonneg_left (tags ha hb _ g hg)
    (mul_pos (fac_pos _) (fac_pos _)).le)
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (powerset_mono.mpr (show B ⊆ D.left B i from subset_union_left)) ?_)
  · apply le_of_eq
    refine sum_congr rfl fun T hT ↦ ?_
    have ht := mem_powerset.mp hT
    have e : D.left B i \ T = D.left (B \ T) i := by
      simp only [left, R, subset_iff, Finset.ext_iff, mem_union, mem_sdiff, mem_compl,
        mem_insert] at *
      grind
    rw [coin, coin, e, D.left_card (sdiff_subset.trans h), pow_add]
    dsimp [g, mass]
    ring
  · intro T hT _
    have ht := mem_powerset.mp hT
    apply mul_nonneg (mul_pos (fac_pos _) (fac_pos _)).le
    apply mul_nonneg (mul_nonneg (pow_nonneg ha.le _) (pow_nonneg (sub_nonneg.mpr hb) _))
    exact expect_nonneg fun x hx ↦ expect_nonneg fun y hy ↦
      hg _ (by simpa [union_sdiff_of_subset ht] using join hx hy disjoint_sdiff_self_right)

end Layout
private def total (t : ℕ) (R : Labels n) := ∑ B ∈ R.powerset, mass t R B

private lemma step_fac (k : ℕ) : fac (k+1) = (k+1 : ℝ) * fac k := by
  simp [fac, Nat.factorial_succ]

private lemma step_total {x : Fin n} {R : Labels n} (hx : x ∉ R) :
    total t (insert x R) = (2*t + R.card + 2 : ℝ) * total t R := by
  rw [total, total, sum_powerset_insert hx, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun B hB ↦ ?_
  have h := mem_powerset.mp hB
  have hb := notMem_mono h hx
  have h₁ : (insert x R \ B).card = (R \ B).card + 1 := by
    rw [card_sdiff_of_subset (h.trans (subset_insert ..)), card_insert_of_notMem hx,
      card_sdiff_of_subset h]
    have := card_le_card h
    omega
  have h₂ : insert x R \ insert x B = R \ B := by
    ext
    simp only [mem_sdiff, mem_insert]
    grind
  have hc : ((R \ B).card : ℝ) + B.card = R.card := by
    exact_mod_cast card_sdiff_add_card_eq_card h
  rw [mass, mass, mass, h₁, h₂, card_insert_of_notMem hb, ← Nat.add_assoc, step_fac,
    ← Nat.add_assoc, step_fac, ← hc]
  push_cast
  ring

private lemma normalization (t : ℕ) (R : Labels n) :
    total t R * (((2*t : ℕ)+1 : ℝ) * Nat.choose (2*t) t) =
    fac (2*t + 1 + R.card) := by
  induction R using Finset.induction_on with
  | empty =>
    have h : (Nat.choose (2*t) t : ℝ) * fac t * fac t = fac (2*t) := by
      unfold fac
      exact_mod_cast (show Nat.choose (2*t) t * t.factorial * t.factorial = (2*t).factorial by
        simpa [two_mul] using Nat.add_choose_mul_factorial_mul_factorial t t)
    simp only [total, powerset_empty, sum_singleton, mass, card_empty, Nat.add_zero,
      sdiff_empty, step_fac, ← h]
    ring
  | @insert x R hx ih =>
    rw [step_total hx, mul_assoc, ih, card_insert_of_notMem hx, ← Nat.add_assoc, step_fac]
    push_cast
    ring

private lemma two_slots (t : ℕ) {x y : Fin n} {R : Labels n}
    (hx : x ∉ insert y R) (hy : y ∉ R) :
    total t (insert x (insert y R)) ≤ 6 * total (t+1) R := by
  induction R using Finset.induction_on with
  | empty =>
    rw [step_total hx, step_total hy, card_insert_of_notMem hy, card_empty]
    simp only [total, powerset_empty, sum_singleton, mass, card_empty, Nat.add_zero,
      sdiff_empty, step_fac]
    push_cast
    have := fac_pos t
    have ht : (2*t + 1 + 2 : ℝ) * (2*t + 2) ≤ 6 * (t+1)^2 := by nlinarith
    convert mul_le_mul_of_nonneg_right ht (mul_pos this this).le using 1 <;> ring
  | @insert z S hz ih =>
    have hz' : z ∉ insert x (insert y S) := by simp only [mem_insert] at *; grind
    have hs : x ∉ insert y S := by simp only [mem_insert] at *; grind
    have hs' : y ∉ S := by simp only [mem_insert] at *; grind
    rw [insert_comm y z, insert_comm x z, step_total hz', step_total hz,
      card_insert_of_notMem hs, card_insert_of_notMem hs']
    push_cast
    rw [show 2*(t : ℝ) + (S.card + 1 + 1) + 2 = 2*(t+1) + S.card + 2 by ring,
      mul_left_comm (6 : ℝ)]
    exact mul_le_mul_of_nonneg_left (ih hs hs') (by positivity)

private lemma tagged_one (a : ℝ) (x : Fin n) (B : Labels n) :
    (∑ T ∈ B.powerset, coin a B T * (if x ∈ T then 1 else 0)) =
      if x ∈ B then a else 0 := by
  by_cases hx : x ∈ B
  · rw [ite_eq_left hx, ← insert_erase hx, sum_powerset_insert (notMem_erase x B)]
    have no : ∀ T ∈ (B.erase x).powerset, x ∉ T := fun T h ↦
      notMem_mono (mem_powerset.mp h) (notMem_erase _ _)
    simp +contextual only [no, ite_false, mul_zero, sum_const_zero, zero_add, mem_insert_self,
      ite_true, mul_one]
    conv_rhs => rw [← mul_one a, ← total_coin a (B.erase x), mul_sum]
    refine sum_congr rfl fun T h ↦ ?_
    have e : insert x (B.erase x) \ insert x T = B.erase x \ T := by
      ext
      simp only [mem_sdiff, mem_erase, mem_insert]
      grind
    rw [coin, coin, e, card_insert_of_notMem (no T h), pow_succ]
    ring
  · rw [ite_eq_right hx]
    exact sum_eq_zero fun T h ↦ by rw [ite_eq_right (notMem_mono (mem_powerset.mp h) hx), mul_zero]

private lemma oriented (a : ℝ) (t : ℕ) {x y : Fin n} {S : Labels n}
    (hx : x ∉ insert y S) (hy : y ∉ S) :
    avg a t (insert x (insert y S)) (fun B T ↦ if x ∈ T ∧ y ∉ B then 1 else 0) =
      a * total (t+1) S := by
  have eq (B : Labels n) :
      (∑ T ∈ B.powerset, coin a B T * (if x ∈ T ∧ y ∉ B then 1 else 0)) =
      if x ∈ B ∧ y ∉ B then a else 0 := by
    by_cases h : y ∈ B
    · simp [h]
    · simpa [h] using tagged_one a x B
  rw [avg]
  simp_rw [eq]
  rw [sum_powerset_insert hx, sum_powerset_insert hy, sum_powerset_insert hy, total, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun B h ↦ ?_
  have hB := mem_powerset.mp h
  have hx' := notMem_mono (hB.trans (subset_insert ..)) hx
  have hy' := notMem_mono hB hy
  have ne : x ≠ y := (not_or.mp (mt mem_insert.mpr hx)).1
  have e : insert x (insert y S) \ insert x B = insert y (S \ B) := by
    ext
    simp only [mem_insert, mem_sdiff] at *
    grind
  simp only [mem_insert, hx', hy', ne, ne.symm, or_false, false_or, or_self, false_and, ite_false,
    mul_zero, not_true_eq_false, and_false, zero_add, add_zero, not_false_eq_true,
    and_self, ite_true]
  rw [mass, mass, e, card_insert_of_notMem hx', card_insert_of_notMem (show y ∉ S \ B by
    simp [hy])]
  rw [show t+(B.card+1) = t+1+B.card by omega,
    show t+((S \ B).card+1) = t+1+(S \ B).card by omega, mul_comm a]

private lemma crossing (a : ℝ) (ha : 0 < a) (t : ℕ) {x y : Fin n} {R : Labels n}
    (hx : x ∈ R) (hy : y ∈ R) (hne : x ≠ y) :
    a / 3 * total t R ≤ avg a t R (fun B T ↦
      if (x ∈ T ∧ y ∉ B) ∨ (y ∈ T ∧ x ∉ B) then 1 else 0) := by
  let S := (R.erase x).erase y
  have hy' : y ∉ S := notMem_erase _ _
  have hx' : x ∉ insert y S := by simp [S, hne]
  have e : insert x (insert y S) = R := by
    unfold S
    rw [insert_erase (mem_erase.mpr ⟨hne.symm,hy⟩), insert_erase hx]
  have h₁ := oriented a t hx' hy'
  have h₂ := oriented a t (show y ∉ insert x S by simp [hne.symm,hy'])
    (show x ∉ S by simp [S])
  rw [e] at h₁
  rw [insert_comm, e] at h₂
  have h := two_slots t hx' hy'
  rw [e] at h
  apply le_trans (b := a * total (t+1) S + a * total (t+1) S)
  · linarith [mul_le_mul_of_nonneg_left h ha.le]
  conv_lhs => arg 1; rw [← h₁]
  conv_lhs => arg 2; rw [← h₂]
  unfold avg
  rw [← sum_add_distrib]
  refine le_of_eq (sum_congr rfl fun B _ ↦ ?_)
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun T ht ↦ ?_
  have := mem_powerset.mp ht
  rw [← mul_add]
  dsimp only
  split_ifs <;> grind

private abbrev Pairs (n m L : ℕ) := (Fin m × Fin L × Bool) ↪ Fin n
private abbrev Bits (m L : ℕ) := Fin m → Finset (Fin L)

private def useful (P : Pairs n m L) (B T : Labels n) : Bits m L := fun i ↦
  univ.filter fun l ↦ (P (i,l,true) ∈ T ∧ P (i,l,false) ∉ B) ∨
    (P (i,l,false) ∈ T ∧ P (i,l,true) ∉ B)

private def active (a : ℝ) (u : Bits m L) : Finset (Fin m) := by
  classical
  exact univ.filter fun i ↦ a*L/6 ≤ (u i).card

private lemma avg_sum {ι : Type} [Fintype ι] (a : ℝ) (t : ℕ) (R : Labels n)
    (f : ι → Labels n → Labels n → ℝ) :
    avg a t R (fun B T ↦ ∑ i, f i B T) = ∑ i, avg a t R (f i) := by
  simp only [avg, mul_sum]
  simp_rw [sum_comm (s := univ) (t := R.powerset)]
  exact sum_congr rfl fun B _ ↦ sum_comm

private lemma many (a : ℝ) (ha : 0 < a) (t : ℕ) (R : Labels n)
    (P : Pairs n m L) (hp : ∀ z, P z ∈ R) :
    m * (L : ℝ) * (a/3 * total t R) ≤
      avg a t R (fun B T ↦ ∑ i, ((useful P B T i).card : ℝ)) := by
  have eq (B T : Labels n) (i : Fin m) :
      ((useful P B T i).card : ℝ) =
      ∑ l : Fin L, if (P (i,l,true) ∈ T ∧ P (i,l,false) ∉ B) ∨
        (P (i,l,false) ∈ T ∧ P (i,l,true) ∉ B) then (1 : ℝ) else 0 := by
    simp [useful]
  simp_rw [eq]
  rw [avg_sum, mul_assoc]
  conv_lhs => rw [← Fintype.card_fin m, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i _ ↦ ?_
  rw [avg_sum]
  simpa using (sum_le_sum (s := univ) fun (l : Fin L) _ ↦ crossing a ha t
    (hp (i,l,true)) (hp (i,l,false)) (P.injective.ne (by simp)))

private lemma few (a : ℝ) (ha : 0 < a) (u : Bits m L)
    (h : ¬a*m/24 ≤ (active a u).card) :
    (∑ i, ((u i).card : ℝ)) ≤ m * (L : ℝ) * (a/4) := by
  classical
  have b : (∑ i, ((u i).card : ℝ)) ≤
      ∑ i, (a*L/6 + if i ∈ active a u then (L : ℝ) else 0) := by
    refine sum_le_sum fun i _ ↦ ?_
    split
    · have hi : ((u i).card : ℝ) ≤ L := by
        exact_mod_cast (card_le_univ (u i)).trans (le_of_eq (Fintype.card_fin _))
      exact le_add_of_nonneg_of_le (by positivity) hi
    · rename_i hi
      simp only [active, mem_filter, mem_univ, true_and, not_le] at hi
      simpa using hi.le
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter] at b
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at b
  linarith [mul_le_mul_of_nonneg_right (not_le.mp h).le (Nat.cast_nonneg (α := ℝ) L),
    show 0 ≤ a*m*L by positivity]

private lemma abundant {a H : ℝ} (ha : 0 < a) (hb : a ≤ 1) (hH : 0 ≤ H)
    (hm : 0 < m) (hL : 0 < L) (t : ℕ) (R : Labels n)
    (P : Pairs n m L) (hp : ∀ z, P z ∈ R) (g : Labels n → Labels n → ℝ)
    (hn : ∀ B ⊆ R, ∀ T ⊆ B, 0 ≤ g B T)
    (hg : ∀ B ⊆ R, ∀ T ⊆ B, a*m/24 ≤ (active a (useful P B T)).card → H ≤ g B T) :
    a/12 * total t R * H ≤ avg a t R g := by
  let C : ℝ := m * (L : ℝ)
  have hc : 0 < C := by unfold C; positivity
  let F := fun B T ↦ ∑ i, ((useful P B T i).card : ℝ)
  have point (B : Labels n) (h : B ⊆ R) (T : Labels n) (ht : T ⊆ B) :
      F B T * H ≤ C * (a/4) * H + C * g B T := by
    by_cases e : a*m/24 ≤ (active a (useful P B T)).card
    · have le : F B T ≤ C := by
        have := sum_le_sum (s := univ) fun i _ ↦ card_le_univ (useful P B T i)
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
        unfold F C
        exact_mod_cast this
      exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul le (hg B h T ht e) hH hc.le)
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (few a ha _ e) hH)
      (mul_nonneg hc.le (hn B h T ht))
  have bound : avg a t R F * H ≤ total t R * (C * (a/4) * H) + C * avg a t R g := by
    unfold avg total
    rw [sum_mul, sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun B h ↦ ?_
    conv_rhs => lhs; rw [← mul_one (mass t R B), ← total_coin a B]
    rw [mul_assoc, mul_assoc, mul_left_comm C, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (mul_pos (fac_pos _) (fac_pos _)).le
    rw [sum_mul, sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun T ht ↦ ?_
    rw [mul_assoc, mul_left_comm C, ← mul_add]
    exact mul_le_mul_of_nonneg_left (point B (mem_powerset.mp h) T (mem_powerset.mp ht))
      (mul_nonneg (pow_nonneg ha.le _) (pow_nonneg (sub_nonneg.mpr hb) _))
  have h : C * (a/3 * total t R) ≤ avg a t R F := many a ha t R P hp
  apply le_of_mul_le_mul_left _ hc
  linarith [mul_le_mul_of_nonneg_right h hH]

open scoped symmDiff

private def toggle (w : Bits m L) (z : Fin m × Fin L × Bool) :=
  (z.1, z.2.1, if z.2.1 ∈ w z.1 then !z.2.2 else z.2.2)

private lemma twice (w : Bits m L) : Function.Involutive (toggle w) := by
  rintro ⟨i,l,b⟩
  by_cases h : l ∈ w i <;> simp [toggle, h]

private def swapNames (P : Pairs n m L) (w : Bits m L) :=
  Equiv.Perm.viaEmbedding (Equiv.mk (toggle w) (toggle w) (twice w) (twice w)) P

private lemma swap_pair (P : Pairs n m L) (w : Bits m L) (z : Fin m × Fin L × Bool) :
    swapNames P w (P z) = P (toggle w z) :=
  Equiv.Perm.viaEmbedding_apply _ _ _

private lemma swap_other (P : Pairs n m L) (w : Bits m L) {x : Fin n}
    (h : x ∉ Set.range P) : swapNames P w x = x :=
  Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ h

private lemma twice_names (P : Pairs n m L) (w : Bits m L) :
    Function.Involutive (swapNames P w) := by
  intro x
  by_cases hx : x ∈ Set.range P
  · obtain ⟨z,rfl⟩ := hx
    rw [swap_pair, swap_pair, twice w z]
  rw [swap_other P w hx, swap_other P w hx]

private def flip (P : Pairs n m L) (w : Bits m L) (X : Labels n) :=
  X.image (swapNames P w)

private lemma mem_flip (P : Pairs n m L) (w : Bits m L) (X : Labels n) (x : Fin n) :
    x ∈ flip P w X ↔ swapNames P w x ∈ X := by
  rw [flip, mem_image]
  constructor
  · rintro ⟨y,h,rfl⟩
    rwa [twice_names P w y]
  exact fun h ↦ ⟨_,h,twice_names P w x⟩

private lemma card_flip (P : Pairs n m L) (w : Bits m L) (X : Labels n) :
    (flip P w X).card = X.card :=
  card_image_of_injective _ (swapNames P w).injective

private lemma flip_flip (P : Pairs n m L) (w : Bits m L) (X : Labels n) :
    flip P w (flip P w X) = X := by
  ext x
  rw [mem_flip, mem_flip, twice_names P w x]

private lemma inside {P : Pairs n m L} {R : Labels n} (hp : ∀ z, P z ∈ R)
    (w : Bits m L) {X : Labels n} (h : X ⊆ R) : flip P w X ⊆ R := by
  intro x hx
  by_cases e : x ∈ Set.range P
  · obtain ⟨z,rfl⟩ := e
    exact hp _
  rw [mem_flip, swap_other P w e] at hx
  exact h hx

private lemma invariant (P : Pairs n m L) (w : Bits m L) (B T : Labels n) :
    useful P (flip P w B) (flip P w T) = useful P B T := by
  funext i
  ext l
  by_cases h : l ∈ w i <;>
    simp [useful, mem_flip, swap_pair, toggle, h, or_comm]

private def mask (P : Pairs n m L) (B T : Labels n) (w : Bits m L) : Bits m L :=
  fun i ↦ w i ∩ useful P B T i

private lemma fixed_mid (P : Pairs n m L) (B T : Labels n) (h : T ⊆ B) (w : Bits m L) :
    flip P (mask P B T w) B \ flip P (mask P B T w) T = B \ T := by
  ext x
  rw [mem_sdiff, mem_sdiff, mem_flip, mem_flip]
  by_cases hx : x ∈ Set.range P
  · obtain ⟨⟨i,l,b⟩,rfl⟩ := hx
    rw [swap_pair]
    by_cases he : l ∈ mask P B T w i
    · simp only [toggle, he, ite_true]
      simp only [mask, mem_inter, useful, mem_filter] at he
      cases b <;> simp only [Bool.not_true, Bool.not_false] <;> grind
    simp [toggle, he]
  rw [swap_other P _ hx]

-- The mask depends on the current cut, but usefulness survives every flip.
-- Consequently applying the same mask twice restores both sets.
private lemma stable {P : Pairs n m L} {R : Labels n} (hp : ∀ z, P z ∈ R)
    (a : ℝ) (t : ℕ) (f : Labels n → Labels n → ℝ) (w : Bits m L) :
    avg a t R (fun B T ↦ f (flip P (mask P B T w) B) (flip P (mask P B T w) T)) =
    avg a t R f := by
  let Z := R.powerset.sigma fun B ↦ B.powerset
  let g : (Σ _ : Labels n, Labels n) → (Σ _ : Labels n, Labels n) := fun z ↦
    ⟨flip P (mask P z.1 z.2 w) z.1, flip P (mask P z.1 z.2 w) z.2⟩
  have ok : ∀ z ∈ Z, g z ∈ Z := by
    rintro ⟨B,T⟩ hz
    simp only [Z, g, mem_sigma, mem_powerset] at *
    exact ⟨inside hp _ hz.1, image_mono _ hz.2⟩
  have inv : ∀ z ∈ Z, g (g z) = z := by
    rintro ⟨B,T⟩ _
    have h (v : Bits m L) : mask P (flip P v B) (flip P v T) w = mask P B T w := by
      unfold mask
      rw [invariant]
    simp only [g, h, flip_flip]
  unfold avg
  simp only [mul_sum, sum_sigma']
  refine sum_nbij' g g ok ok inv inv ?_
  rintro ⟨B,T⟩ hz
  simp only [mem_sigma, mem_powerset] at hz
  have h := inside hp (mask P B T w) hz.1
  simp only [g, mass, coin, card_sdiff_of_subset h, card_sdiff_of_subset hz.1, card_flip,
    fixed_mid _ _ _ hz.2]

private def old (P : Pairs n m L) (B : Labels n) : Bits m L :=
  fun j ↦ univ.filter fun l ↦ P (j,l,true) ∉ B

-- Translate fair bits by the original suffix indicators so that a set bit
-- places the true endpoint in the suffix, whichever orientation we started with.
private def offset (P : Pairs n m L) (B : Labels n) : Bits m L ≃ Bits m L where
  toFun w j := w j ∆ old P B j
  invFun w j := w j ∆ old P B j
  left_inv _ := funext fun _ ↦ symmDiff_symmDiff_cancel_right ..
  right_inv _ := funext fun _ ↦ symmDiff_symmDiff_cancel_right ..

private def orient (P : Pairs n m L) (B T : Labels n) (w : Bits m L) :=
  flip P (mask P B T (offset P B w))

private def mix (P : Pairs n m L) (f : Labels n → Labels n → ℝ) (B T : Labels n) :=
  𝔼 w, f (orient P B T w B) (orient P B T w T)

private lemma mix_avg {P : Pairs n m L} {R : Labels n} (hp : ∀ z, P z ∈ R)
    (a : ℝ) (t : ℕ) (f : Labels n → Labels n → ℝ) :
    avg a t R (mix P f) = avg a t R f := by
  let F := fun (w : Bits m L) B T ↦ f (flip P (mask P B T w) B) (flip P (mask P B T w) T)
  have e (B T : Labels n) : mix P f B T = 𝔼 w, F w B T :=
    Fintype.expect_equiv (offset P B) _ _ fun _ ↦ rfl
  trans 𝔼 w, avg a t R (F w)
  · unfold avg
    simp_rw [e, mul_expect, ← expect_sum_comm, mul_expect, ← expect_sum_comm]
  simp only [F, stable hp, expect_const, univ_nonempty]

private def base (P : Pairs n m L) (B T : Labels n) (j : Fin m) :=
  (old P B j \ useful P B T j).card

private lemma count (P : Pairs n m L) {B T : Labels n} (ht : T ⊆ B) (w : Bits m L)
    (j : Fin m) :
    (old P (orient P B T w B) j).card = hidden (useful P B T) (base P B T) w j := by
  have eq : old P (orient P B T w B) j =
      (old P B j \ useful P B T j) ∪ (w j ∩ useful P B T j) := by
    ext l
    simp only [old, orient, mem_filter, mem_univ, true_and, mem_flip, swap_pair, toggle,
      mem_union, mem_inter, mem_sdiff, mask, offset, Equiv.coe_fn_mk, mem_symmDiff, useful]
    split <;> grind
  rw [eq, card_union_of_disjoint]
  · rfl
  exact disjoint_left.mpr fun _ h h' ↦ (mem_sdiff.mp h).2 (mem_inter.mp h').2

private lemma pick (X : Labels n) (f : Row n → ℝ) :
    ∃ x ∈ orders X, f x ≤ 𝔼 y ∈ orders X, f y :=
  exists_le_of_expect_le (card_pos.mp (by rw [card_orders]; exact Nat.factorial_pos _)) le_rfl

-- Choose the middle orders before revealing the orientation. The prefix is common
-- to all queries, while the suffix can depend on both query and orientation.
private lemma select_orders {H : ℝ}
    (X : Bits m L → Labels n) (Y : Fin m → Labels n) (Z : Bits m L → Fin m → Labels n)
    (f : Row n → Row n → Row n → ℝ)
    (h : ∀ (x : Bits m L → Row n) (y : Fin m → Row n) (z : Bits m L → Fin m → Row n),
      (∀ w, x w ∈ orders (X w)) → (∀ i, y i ∈ orders (Y i)) →
      (∀ w i, z w i ∈ orders (Z w i)) → H ≤ 𝔼 w, ∑ i, f (x w) (y i) (z w i)) :
    H ≤ 𝔼 w, ∑ i, 𝔼 x ∈ orders (X w), 𝔼 y ∈ orders (Y i),
      𝔼 z ∈ orders (Z w i), f x y z := by
  choose y hy ey using fun i ↦ pick (Y i) fun y ↦
    𝔼 w, 𝔼 x ∈ orders (X w), 𝔼 z ∈ orders (Z w i), f x y z
  choose x hx ex using fun w ↦ pick (X w) fun x ↦
    ∑ i, 𝔼 z ∈ orders (Z w i), f x (y i) z
  choose z hz ez using fun w i ↦ pick (Z w i) (f (x w) (y i))
  apply le_trans (h x y z hx hy hz)
  apply le_trans (expect_le_expect fun w _ ↦ (sum_le_sum (fun i _ ↦ ez w i)).trans (ex w))
  simp_rw [expect_sum_comm]
  refine sum_le_sum fun i _ ↦ (ey i).trans_eq ?_
  rw [expect_comm]
  exact expect_congr rfl fun _ _ ↦ expect_comm _ _ _

private lemma evaluate {a H : ℝ} (ha : a ≤ 1) (ht : 0 < t) (D : Layout n m t)
    (f : Row n → ℝ) (h : a/12 * total t D.R * H ≤ avg a t D.R (D.pay f))
    (h' : (1-a)^t * avg a t D.R (D.pay f) ≤ ∑ l ∈ orders univ, f l) :
    a/12 * ((1-a)^t / (((2*t : ℕ)+1 : ℝ) * Nat.choose (2*t) t)) * H ≤
      𝔼 l ∈ orders univ, f l := by
  have hR : 2*t + 1 + D.R.card = n := by
    have e := card_add_card_compl (insert D.p D.A)
    rw [card_insert_of_notMem D.hp, D.ha, Fintype.card_fin] at e
    exact e
  have norm := normalization t D.R
  rw [hR] at norm
  have hc := Nat.choose_pos (show t < 2*t by omega).le
  have pos : 0 < (((2*t : ℕ)+1 : ℝ) * Nat.choose (2*t) t) := by positivity
  rw [expect_eq_sum_div_card, card_orders, card_univ, Fintype.card_fin]
  apply (le_div_iff₀ (fac_pos n)).mpr
  rw [← norm]
  apply le_trans _ ((mul_le_mul_of_nonneg_left h
    (pow_nonneg (sub_nonneg.mpr ha) t)).trans h')
  apply le_of_eq
  field_simp

private lemma post_count (D : Layout n m t) (P : Pairs n m L)
    (hp : ∀ z, P z ∈ D.R) (B : Labels n) (i : Fin m)
    {z : Row n} (hz : z ∈ orders (D.right B i)) (j : Fin m) :
    (univ.filter fun l : Fin L ↦ P (j,l,true) ∈ z) = old P B j := by
  ext l
  have h := hp (j,l,true)
  have h' : P (j,l,true) ∉ D.W i := fun e ↦
    (mem_compl.mp h) (mem_insert_of_mem (D.sub i e))
  simp only [old, mem_filter, ← List.mem_toFinset, (mem_orders.mp hz).2,
    Layout.right, mem_union, mem_sdiff, h, h', or_false, true_and]

/-- A lower bound for uniform orders from query-specific cuts with shared
prefix lengths and hidden pair orientations. The tag rate can be any real
in the stated range. -/
public theorem tagged_cut {n m L t : ℕ} (hm : 0 < m) (hL : 0 < L) (ht : 0 < t)
    (p : Fin n) (A : Finset (Fin n)) (ha : A.card = 2*t) (hp : p ∉ A)
    (pair : (Fin m × Fin L × Bool) ↪ Fin n)
    (hpair : ∀ z, pair z ∉ insert p A)
    (W : Fin m → Finset (Fin n)) (hw : ∀ i, W i ∈ A.powersetCard t)
    (hinj : Function.Injective W)
    {α H : ℝ} (hα : 0 < α) (hα' : α ≤ 1/8) (hH : 0 ≤ H)
    (score : List (Fin n) → ℝ) (hn : ∀ l ∈ orders univ, 0 ≤ score l)
    (good : ∀ (active : Finset (Fin m)) (useful : Fin m → Finset (Fin L))
      (shift : Fin m → ℕ)
      (pre : (Fin m → Finset (Fin L)) → List (Fin n))
      (mid : Fin m → List (Fin n))
      (post : (Fin m → Finset (Fin L)) → Fin m → List (Fin n)),
      α*m/24 ≤ active.card →
      (∀ i ∈ active, α*L/6 ≤ (useful i).card) →
      (∀ w w', (pre w).length = (pre w').length) →
      (∀ w i, pre w ++ mid i ++ (p :: post w i) ∈ orders univ) →
      (∀ w i, (post w i).toFinset ∩ A = W i) →
      (∀ w i j, (univ.filter fun l : Fin L ↦ pair (j,l,true) ∈ post w i).card =
        hidden useful shift w j) →
      H ≤ 𝔼 w, ∑ i, score (pre w ++ mid i ++ (p :: post w i))) :
    α/12 * ((1-α)^t / (((2*t : ℕ)+1 : ℝ) * Nat.choose (2*t) t)) * H ≤
      𝔼 l ∈ orders univ, score l := by
  classical
  let D : Layout n m t := ⟨p,A,ha,hp,W,hw,hinj⟩
  have hp' : ∀ z, pair z ∈ D.R := fun z ↦ mem_compl.mpr (hpair z)
  have hb : α ≤ 1 := by linarith
  apply evaluate hb ht D score _ (D.lower hα hb score hn)
  rw [← mix_avg hp']
  apply abundant hα hb hH hm hL t D.R pair hp'
  · intro B h T ht
    refine expect_nonneg fun w _ ↦ sum_nonneg fun i _ ↦ expect_nonneg fun x hx ↦
      expect_nonneg fun y hy ↦ expect_nonneg fun z hz ↦ hn _ ?_
    have h' : orient pair B T w B ⊆ D.R := inside hp' _ h
    have ht' : orient pair B T w T ⊆ orient pair B T w B := image_mono _ ht
    exact D.probe h' i (D.split h' ht' i hx hy) hz
  intro B h T hT hactive
  let X := fun w ↦ orient pair B T w T
  let Y := D.left (B \ T)
  let Z := fun w ↦ D.right (orient pair B T w B)
  have h' (w : Bits m L) : orient pair B T w B ⊆ D.R := inside hp' _ h
  have ht' (w : Bits m L) : X w ⊆ orient pair B T w B := image_mono _ hT
  unfold mix Layout.pay orient
  simp_rw [fixed_mid pair B T hT]
  apply select_orders X Y Z (fun x y z ↦ score (x ++ y ++ (p :: z)))
  intro x y z hx hy hz
  apply good (active α (useful pair B T)) (useful pair B T) (base pair B T)
    x y z hactive
  · exact fun i hi ↦ (mem_filter.mp hi).2
  · intro w v
    rw [len (hx w), len (hx v)]
    simp only [X, orient, card_flip]
  · intro w i
    apply D.probe (h' w) i _ (hz w i)
    apply D.split (h' w) (ht' w) i (hx w)
    unfold X orient
    rw [fixed_mid pair B T hT]
    exact hy i
  · intro w i
    rw [(mem_orders.mp (hz w i)).2]
    exact (D.partition (h' w) i).2.2.2
  · intro w i j
    rw [post_count D pair hp' _ i (hz w i) j]
    exact count pair hT w j

end ProphetSeparation.PolyMemory

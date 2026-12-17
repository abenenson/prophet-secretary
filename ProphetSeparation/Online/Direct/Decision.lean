module

public import ProphetSeparation.Online.Direct.Covariance
public import ProphetSeparation.Online.Phase.Prices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Pricing by the conditional mean

For a fixed arriving identity we sample the following set from the other labels.
The lookup fixes only its size and its designated members. The expected action
loss is controlled by deletion crossings, which telescope across the phase.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Online.Direct

open Finset Phase
open scoped BigOperators

/-- Loss when using threshold μ with actual continuation value y. -/
def regret (x μ y : ℝ) := max x y - if μ < x then x else y

/-- The upper level set includes the boundary. -/
def high (x y : ℝ) : ℝ := if x ≤ y then 1 else 0

variable {α : Type} [DecidableEq α] {P D C : Finset α} {s : ℕ} {f : Finset α → ℝ}

/-- The precomputed threshold for child size s and designated remainder C. -/
def lookup (P D : Finset α) (f : Finset α → ℝ) (s : ℕ) (C : Finset α) :=
  𝔼 R ∈ (P \ D).powersetCard (s - C.card), f (R ∪ C)

private theorem regret_cov {β : Type} {F : Finset β} (hF : F.Nonempty) (u : β → ℝ)
    (x : ℝ) :
    (𝔼 i ∈ F, regret x (𝔼 j ∈ F, u j) (u i)) ≤ cov F u (fun i ↦ high x (u i)) := by
  let μ := 𝔼 j ∈ F, u j
  let a : ℝ := if μ < x then 0 else 1
  have h (i) (_ : i ∈ F) :
      regret x μ (u i) ≤ (u i - μ) * (high x (u i) - a) := by
    unfold regret high a
    rw [max_def]
    split_ifs <;> linarith
  refine (expect_le_expect h).trans_eq ?_
  simp only [sub_mul, mul_sub, expect_sub_distrib, ← expect_mul, ← mul_expect, expect_const hF]
  unfold μ cov
  ring

private theorem high_mono (x : ℝ) : Monotone (high x) := by
  intro a b hab
  unfold high
  split_ifs <;> linarith

private theorem remaining {R : Finset α} (h : R ∈ P.powersetCard s) :
    R \ D ∈ (P \ D).powersetCard (s - (R ∩ D).card) := by
  obtain ⟨hR, rfl⟩ := mem_powersetCard.mp h
  exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hR Subset.rfl, by
    have := card_sdiff_add_card_inter R D
    omega⟩

private theorem condition (P D : Finset α) (s : ℕ) (u v : Finset α → ℝ)
    (h : ∀ C ⊆ P, C ⊆ D → C.card ≤ s → s - C.card ≤ (P \ D).card →
      (𝔼 R ∈ (P \ D).powersetCard (s - C.card), u (R ∪ C)) ≤
        𝔼 R ∈ (P \ D).powersetCard (s - C.card), v (R ∪ C)) :
    (𝔼 R ∈ P.powersetCard s, u R) ≤ 𝔼 R ∈ P.powersetCard s, v R := by
  let key := fun R : Finset α ↦ R ∩ D
  have hm (R) (hr : R ∈ P.powersetCard s) :
      key R ∈ (P.powersetCard s).image key := mem_image_of_mem _ hr
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card,
    ← sum_fiberwise_of_maps_to hm, ← sum_fiberwise_of_maps_to hm v]
  refine div_le_div_of_nonneg_right (sum_le_sum fun C hC ↦ ?_) (by positivity)
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hC
  have hs := mem_powersetCard.mp hS
  have hp : key S ⊆ P := inter_subset_left.trans hs.1
  have hd : key S ⊆ D := inter_subset_right
  have hc : (key S).card ≤ s := (card_le_card inter_subset_left).trans_eq hs.2
  let F := (P \ D).powersetCard (s - (key S).card)
  have hn : F.Nonempty := ⟨_, remaining hS⟩
  have eq (w : Finset α → ℝ) :
      (∑ R ∈ P.powersetCard s with key R = key S, w R) =
        F.card * 𝔼 R ∈ F, w (R ∪ key S) := by
    rw [card_mul_expect]
    refine sum_bij' (fun R _ ↦ R \ D) (fun R _ ↦ R ∪ key S) ?_ ?_ ?_ ?_ ?_
    · intro R hR
      obtain ⟨hr, he⟩ := mem_filter.mp hR
      unfold F
      rw [← he]
      exact remaining hr
    · intro R hR
      obtain ⟨hr, he⟩ := mem_powersetCard.mp hR
      have hdis : Disjoint R (key S) := disjoint_left.mpr fun i hi hi' ↦
        (mem_sdiff.mp (hr hi)).2 (hd hi')
      refine mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨union_subset (hr.trans sdiff_subset) hp, ?_⟩, ?_⟩
      · rw [card_union_of_disjoint hdis, he, Nat.sub_add_cancel hc]
      · change (R ∪ key S) ∩ D = key S
        grind
    · intro R hR
      rw [← (mem_filter.mp hR).2]
      exact sdiff_union_inter ..
    · intro R hR
      have hr := (mem_powersetCard.mp hR).1
      ext i
      grind
    · intro R hR
      rw [← (mem_filter.mp hR).2, show R \ D ∪ key R = R from sdiff_union_inter ..]
  rw [eq u, eq v]
  exact mul_le_mul_of_nonneg_left (h _ hp hd hc (powersetCard_nonempty.mp hn)) (by positivity)

/-- Sum of the changes in a statistic on deleting one member. -/
def crossings (g : Finset α → ℝ) (R : Finset α) := ∑ i ∈ R, (g R - g (R.erase i))

/-- Average action gap conditional on the current identity and mark. -/
def loss (P D : Finset α) (f : Finset α → ℝ) (x : ℝ) (s : ℕ) :=
  𝔼 R ∈ P.powersetCard s, regret x (lookup P D f s (R ∩ D)) (f R)

/-- Lipschitz hypothesis restricted to exchanges of two undesignated labels. -/
def Swaps (P D : Finset α) (f : Finset α → ℝ) (s : ℕ) (d : ℝ) :=
  ∀ R ∈ P.powersetCard s, ∀ i ∈ R, i ∉ D → ∀ j ∈ P \ D, j ∉ R →
    f R - f (insert j (R.erase i)) ≤ d

theorem loss_le {x d : ℝ} (hd : 0 ≤ d) (hf : Monotone f) (hs : Swaps P D f s d) :
    loss P D f x s ≤ d * 𝔼 R ∈ P.powersetCard s, crossings (high x ∘ f) R := by
  unfold loss
  rw [mul_expect]
  apply condition P D s
  intro C hp hc hcard hk
  let F := (P \ D).powersetCard (s - C.card)
  have hj (R) (hr : R ∈ F) : (R ∪ C) ∩ D = C := by
    have := (mem_powersetCard.mp hr).1
    grind
  have he (i) (hi : i ∈ P \ D) (R : Finset α) :
      R.erase i ∪ C = (R ∪ C).erase i := by
    ext j
    grind
  let u := fun R ↦ f (R ∪ C)
  let g := high x ∘ f
  have hg : Monotone g := (high_mono x).comp hf
  have hswap (R) (hr : R ∈ F) (i) (hi : i ∈ R) (j) (hjp : j ∈ P \ D) (hn : j ∉ R) :
      u R - u (insert j (R.erase i)) ≤ d := by
    obtain ⟨hrp, hrc⟩ := mem_powersetCard.mp hr
    have hdis : Disjoint R C := disjoint_left.mpr fun l hl hl' ↦
      (mem_sdiff.mp (hrp hl)).2 (hc hl')
    have hm : R ∪ C ∈ P.powersetCard s := mem_powersetCard.mpr
      ⟨union_subset (hrp.trans sdiff_subset) hp,
       by rw [card_union_of_disjoint hdis, hrc, Nat.sub_add_cancel hcard]⟩
    unfold u
    rw [insert_union, he i (hrp hi)]
    exact hs _ hm i (mem_union_left _ hi) (mem_sdiff.mp (hrp hi)).2 j hjp (by grind)
  rw [expect_congr rfl (g := fun R ↦ regret x (𝔼 T ∈ F, u T) (u R))
    (fun R hr ↦ by rw [hj R hr]; rfl)]
  refine (regret_cov (powersetCard_nonempty.mpr hk) u x).trans ?_
  refine (covariance hk hd (f := u) (g := fun R ↦ g (R ∪ C))
    (fun _ _ h ↦ hg (union_subset_union h Subset.rfl)) hswap).trans ?_
  rw [mul_expect]
  refine expect_le_expect fun R hr ↦ mul_le_mul_of_nonneg_left ?_ hd
  have hR := (mem_powersetCard.mp hr).1
  rw [sum_congr rfl (g := fun i ↦ g (R ∪ C) - g ((R ∪ C).erase i))
    (fun i hi ↦ by rw [he i (hR hi)])]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left
    fun _ _ _ ↦ sub_nonneg.mpr (hg (erase_subset ..))

private theorem crossing_mean {g : Finset α → ℝ} (hg : Monotone g)
    {a : ℕ} (hs : s ≤ P.card) (ha : s ≤ a) :
    (𝔼 R ∈ P.powersetCard s, crossings g R) ≤
      a * ((𝔼 R ∈ P.powersetCard s, g R) - 𝔼 R ∈ P.powersetCard (s-1), g R) := by
  cases s with
  | zero => simp [crossings, powersetCard_zero]
  | succ s =>
    have eq (R) (hr : R ∈ P.powersetCard (s+1)) :
        crossings g R = ((s+1 : ℕ) : ℝ) * (g R - down (liftChild g) R) := by
      rw [← (mem_powersetCard.mp hr).2, mul_sub, down, card_mul_expect, crossings,
        sum_sub_distrib, sum_const, nsmul_eq_mul]
      rfl
    rw [expect_congr rfl eq, ← mul_expect, Nat.add_sub_cancel, ← shrink hs g,
      ← expect_sub_distrib]
    apply mul_le_mul_of_nonneg_right (by exact_mod_cast ha)
    refine expect_nonneg fun R hr ↦ sub_nonneg.mpr ?_
    have hn : R.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp hr).2]; omega)
    exact (expect_le_expect fun i _ ↦ hg (erase_subset i R)).trans_eq (expect_const hn _)

private theorem below_floor {x : ℝ} (h : ∀ R ∈ P.powersetCard s, x ≤ f R) :
    loss P D f x s ≤ 0 := by
  have aux (R) (hr : R ∈ P.powersetCard s) :
      regret x (lookup P D f s (R ∩ D)) (f R) = 0 := by
    let C := R ∩ D
    have hp : C ⊆ P := inter_subset_left.trans (mem_powersetCard.mp hr).1
    have hc : C ⊆ D := inter_subset_right
    have hcard : C.card ≤ s :=
      (card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp hr).2
    have hn : ((P \ D).powersetCard (s - C.card)).Nonempty := ⟨_, remaining hr⟩
    have hx : x ≤ lookup P D f s C := by
      unfold lookup
      rw [← expect_const hn x]
      refine expect_le_expect fun T ht ↦ h _ ?_
      obtain ⟨htp, htc⟩ := mem_powersetCard.mp ht
      have hdis : Disjoint T C := disjoint_left.mpr fun l hl hl' ↦
        (mem_sdiff.mp (htp hl)).2 (hc hl')
      exact mem_powersetCard.mpr ⟨union_subset (htp.trans sdiff_subset) hp,
        by rw [card_union_of_disjoint hdis, htc, Nat.sub_add_cancel hcard]⟩
    rw [regret, max_eq_right (h R hr), ite_eq_right (not_lt.mpr hx), sub_self]
  unfold loss
  rw [expect_congr rfl aux]
  simp

/-- The sum over a phase pays at most one crossing per identity and mark.
The singleton step has zero loss since the following set is empty. -/
theorem phase_loss {x z d : ℝ} {e a : ℕ} (hea : e ≤ a) (ha : a ≤ P.card + 1)
    (hd : 0 ≤ d) (hf : Monotone f)
    (hz : ∀ R : Finset α, e ≤ R.card → z ≤ f R)
    (hs : ∀ s ∈ Ico e a, Swaps P D f s d) :
    (∑ s ∈ Ico e a, loss P D f x s) ≤ d * a * (if z < x then 1 else 0) := by
  split
  next =>
    let g := high x ∘ f
    let F := fun s : ℕ ↦ 𝔼 R ∈ P.powersetCard (s-1), g R
    have hg : Monotone g := (high_mono x).comp hf
    have bound (s) (h : s ∈ Ico e a) :
        loss P D f x s ≤ d * a * (F (s+1) - F s) := by
      obtain ⟨_, hu⟩ := mem_Ico.mp h
      rw [mul_assoc]
      exact (loss_le hd hf (hs s h)).trans (mul_le_mul_of_nonneg_left
        (crossing_mean hg (by omega) hu.le) hd)
    have he : 0 ≤ F e := expect_nonneg fun _ _ ↦ by
      simp only [g, Function.comp_apply, high]; split <;> norm_num
    have hn : (P.powersetCard (a-1)).Nonempty := powersetCard_nonempty.mpr (by omega)
    have hu : F a ≤ 1 :=
      (expect_le_expect (f := g) (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by
        simp only [g, Function.comp_apply, high]; split <;> norm_num).trans_eq (expect_const hn _)
    refine (sum_le_sum bound).trans ?_
    rw [← mul_sum, sum_Ico_sub F hea]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  next h =>
    rw [mul_zero]
    refine sum_nonpos fun s hs ↦ below_floor fun R hr ↦ (le_of_not_gt h).trans (hz _ ?_)
    rw [(mem_powersetCard.mp hr).2]
    exact (mem_Ico.mp hs).1

end ProphetSeparation.Online.Direct

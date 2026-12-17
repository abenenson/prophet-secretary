module

public import ProphetSeparation.Online.Phase.Storage
public import ProphetSeparation.PolyMemory.Variance
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace ProphetSeparation.Online
open Finset PolyMemory
open scoped BigOperators

namespace Phase


variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]

def slice (α : Type) [Fintype α] (t : ℕ) := (univ : Finset α).powersetCard t

@[simp] theorem mem_slice {S : Finset α} {t : ℕ} :
    S ∈ slice α t ↔ S.card = t := by simp [slice,mem_powersetCard]

theorem slice_ne {t : ℕ} (h : t ≤ Fintype.card α) : (slice α t).Nonempty :=
  powersetCard_nonempty.mpr (by simpa)

namespace Group

variable (g : α → β)
def part (S : Finset α) (b : β) := S.filter (fun i ↦ g i = b)
def members (b : β) := part g univ b
def join [DecidableEq α] (D : β → Finset α) := univ.biUnion D
def pieces (S : Finset α) :=
  Fintype.piFinset (fun b ↦ (members g b).powersetCard (Sparse.counts g S b))
def fiber (S : Finset α) := (slice α S.card).filter (fun R ↦ Sparse.counts g R = Sparse.counts g S)
def project (f : Finset α → ℝ) (S : Finset α) := 𝔼 R ∈ fiber g S, f R

variable {g} {S T : Finset α} {D : β → Finset α}

omit [Fintype β] in
theorem pc (S : Finset α) (b : β) :
    Sparse.counts g S b ≤ (members g b).card := card_le_card (filter_subset_filter _ (subset_univ _))

omit [Fintype α] in
theorem total (S : Finset α) :
    ∑ b, Sparse.counts g S b = S.card :=
  (card_eq_sum_card_fiberwise (f := g) (fun _ _ ↦ mem_univ _)).symm

omit [Fintype α] in
theorem card_eq (h : Sparse.counts g S = Sparse.counts g T) : S.card = T.card := by
  rw [← total (g := g) S,h,total]

theorem mem_fiber : T ∈ fiber g S ↔ Sparse.counts g T = Sparse.counts g S := by
  rw [fiber,mem_filter,mem_slice]
  exact and_iff_right_of_imp card_eq

theorem ne (g : α → β) (S : Finset α) : (fiber g S).Nonempty := ⟨S,mem_fiber.mpr rfl⟩

theorem same (h : Sparse.counts g S = Sparse.counts g T) : fiber g S = fiber g T := by
  ext
  rw [mem_fiber,mem_fiber,h]

theorem project_eq (f : Finset α → ℝ) (h : Sparse.counts g S = Sparse.counts g T) :
    project g f S = project g f T := by rw [project,project,same h]

omit [Fintype α] [Fintype β] in
theorem erase [DecidableEq α] (h : Sparse.counts g S = Sparse.counts g T) {i j} (hi : i ∈ S) (hj : j ∈ T)
    (he : g i = g j) : Sparse.counts g (S.erase i) = Sparse.counts g (T.erase j) := by
  have hc (A : Finset α) (x : α) (hx : x ∈ A) (b : β) :
      Sparse.counts g (A.erase x) b = Sparse.counts g A b - if g x = b then 1 else 0 := by
    unfold Sparse.counts
    rw [filter_erase]
    by_cases hb : g x = b
    · rw [card_erase_of_mem (mem_filter.mpr ⟨hx,hb⟩),ite_eq_left hb]
    · simp [hb]
  funext b
  rw [hc _ _ hi,hc _ _ hj,h,he]

omit [Fintype α] in
theorem join_part [DecidableEq α] (g : α → β) (S : Finset α) : join (part g S) = S := by
  ext
  simp [join,part]

theorem each (h : D ∈ pieces g S) {b i} (hi : i ∈ D b) : g i = b :=
  (mem_filter.mp ((mem_powersetCard.mp (Fintype.mem_piFinset.mp h b)).1 hi)).2

theorem part_join [DecidableEq α] (h : D ∈ pieces g S) : part g (join D) = D := by
  funext b
  ext i
  simp only [join,part,mem_filter,mem_biUnion,mem_univ,true_and]
  exact ⟨fun ⟨⟨c,hc⟩,he⟩ ↦ (each h hc).symm.trans he ▸ hc,fun hi ↦ ⟨⟨b,hi⟩,each h hi⟩⟩

theorem join_mem [DecidableEq α] (h : D ∈ pieces g S) : join D ∈ fiber g S := by
  refine mem_fiber.mpr (funext fun b ↦ ?_)
  change (part g (join D) b).card = _
  rw [part_join h]
  exact (mem_powersetCard.mp (Fintype.mem_piFinset.mp h b)).2

theorem part_mem (h : T ∈ fiber g S) : part g T ∈ pieces g S :=
  Fintype.mem_piFinset.mpr fun b ↦ mem_powersetCard.mpr
    ⟨filter_subset_filter _ (subset_univ _),congrFun (mem_fiber.mp h) b⟩

theorem split [DecidableEq α] (g : α → β) (S : Finset α) (f : Finset α → ℝ) :
    project g f S = 𝔼 D ∈ pieces g S, f (join D) := by
  refine expect_bij' (fun T _ ↦ part g T) (fun D _ ↦ join D)
    (fun _ h ↦ part_mem h) (fun _ h ↦ join_mem h) (fun _ _ ↦ join_part ..)
    (fun _ h ↦ part_join h) (fun T _ ↦ ?_)
  rw [join_part]


theorem average (g : α → β) (t : ℕ) (f : Finset α → ℝ) :
    (𝔼 S ∈ slice α t, project g f S) = 𝔼 S ∈ slice α t, f S := by
  let w (S T : Finset α) : ℝ :=
    if Sparse.counts g T = Sparse.counts g S then f T / (fiber g S).card else 0
  have h1 (S : Finset α) (hS : S ∈ slice α t) :
      project g f S = ∑ T ∈ slice α t, w S T := by
    simp only [w,← sum_filter, ← sum_div,project,fiber,expect_eq_sum_div_card,mem_slice.mp hS]
  have h2 (T : Finset α) (hT : T ∈ slice α t) : (∑ S ∈ slice α t, w S T) = f T := by
    have he : (∑ S ∈ slice α t, w S T) = project g (fun _ ↦ f T) T := by
      unfold w project
      rw [expect_eq_sum_div_card, sum_div]
      conv_rhs => unfold fiber; rw [mem_slice.mp hT, sum_filter]
      refine sum_congr rfl fun S _ ↦ ?_
      by_cases h : Sparse.counts g T = Sparse.counts g S
      · rw [ite_eq_left h,ite_eq_left h.symm,← same h]
        simp [fiber,mem_slice.mp hT]
      · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
    rw [he,project,expect_const (ne g T)]
  rw [expect_congr rfl h1,expect_eq_sum_div_card,sum_comm,sum_congr rfl h2,expect_eq_sum_div_card]

theorem reduce {t : ℕ} {f a : Finset α → ℝ}
    (h : ∀ S ∈ slice α t, project g f S ≤ project g a S) :
    (𝔼 S ∈ slice α t, f S) ≤ 𝔼 S ∈ slice α t, a S := by
  rw [← average g t f,← average g t a]
  exact expect_le_expect h

variable [DecidableEq α]

theorem swap (h : D ∈ pieces g S) {b : β} {i j : α} (hi : i ∈ D b)
    (hj : j ∈ members g b) (hu : j ∉ D b) :
    i ∈ join D ∧ j ∉ join D ∧ g i = g j ∧
    join (Function.update D b (insert j ((D b).erase i))) = insert j ((join D).erase i) := by
  have hx := each h hi
  have hy := (mem_filter.mp hj).2
  refine ⟨mem_biUnion.mpr ⟨b,mem_univ _,hi⟩,?_,hx.trans hy.symm,?_⟩
  · intro hm
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp hm
    exact hu ((each h hc).symm.trans hy ▸ hc)
  ext x
  simp only [join,mem_biUnion,mem_univ,true_and,mem_insert,mem_erase]
  constructor
  · rintro ⟨c,hc⟩
    by_cases he : c = b
    · subst c
      rw [Function.update_self] at hc
      exact (mem_insert.mp hc).imp_right fun hl ↦
        ⟨(mem_erase.mp hl).1,b,(mem_erase.mp hl).2⟩
    · rw [Function.update_of_ne he] at hc
      exact Or.inr ⟨fun e ↦ he ((each h hc).symm.trans (e ▸ hx)),c,hc⟩
  · rintro (rfl|⟨hne,c,hc⟩)
    · exact ⟨b,by simp⟩
    · refine ⟨c,?_⟩
      by_cases he : c = b
      · subst c
        rw [Function.update_self]
        exact mem_insert_of_mem (mem_erase.mpr ⟨hne,hc⟩)
      · rwa [Function.update_of_ne he]

/-- Variance on a count fiber, charged to the two endpoints of each
exchange of labels within a group. -/
theorem variance (g : α → β) (S : Finset α) (f : Finset α → ℝ)
    (a : Finset α → α → ℝ)
    (ha : ∀ T ∈ fiber g S, ∀ i ∈ T, 0 ≤ a T i)
    (hs : ∀ T ∈ fiber g S, ∀ i ∈ T, ∀ j ∉ T, g i = g j →
      let U := insert j (T.erase i)
      (f T - f U)^2 ≤ a T i + a U j) :
    varOn (fiber g S) f ≤ project g (fun T ↦ ∑ i ∈ T, a T i) S := by
  have hh := variance_groups (P := members g) (k := Sparse.counts g S) (pc S)
    (f := fun D ↦ f (join D)) (A := fun D _ ↦ a (join D))
    (fun D h b i hi ↦ ha _ (join_mem h) _ (mem_biUnion.mpr ⟨b,mem_univ _,hi⟩))
    (fun D h _ _ hi _ hj hu ↦ by
      obtain ⟨h1,h2,h3,h4⟩ := swap h hi hj hu
      dsimp
      rw [h4]
      exact hs _ (join_mem h) _ h1 _ h2 h3)
  change project g (fun T ↦ (f T - project g f S)^2) S ≤ _
  rw [split,split g S f,split]
  refine hh.trans_eq (expect_congr rfl fun D h ↦ ?_)
  rw [← sum_fiberwise (join D) g (a (join D))]
  exact sum_congr rfl fun b _ ↦ by
    change _ = ∑ i ∈ part g (join D) b, _
    rw [part_join h]

end Group

end Phase

end ProphetSeparation.Online

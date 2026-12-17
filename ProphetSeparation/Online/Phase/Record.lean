module

public import ProphetSeparation.Online.Phase.Sparse
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace ProphetSeparation.Online
open Finset

namespace Phase


variable {α : Type} [DecidableEq α] {B : ℕ}

/-- A sufficient statistic for unlabeled deletions given the identity just
observed. It is maintained on *all* sets, including overflowing ones. -/
structure Record (α : Type) [DecidableEq α] (B : ℕ) where
  key : Finset α → Fin (2^B)
  step : ∀ {S T : Finset α} {i : α}, i ∈ S → i ∈ T → key S = key T →
    key (S.erase i) = key (T.erase i)

namespace Record

theorem pack {X : Type} [Fintype X] (f : Finset α → X)
    (he : ∀ {S T : Finset α} {i : α}, i ∈ S → i ∈ T → f S = f T →
      f (S.erase i) = f (T.erase i)) (hc : Fintype.card X ≤ 2^B) :
    ∃ r : Record α B, ∀ {S T}, r.key S = r.key T → f S = f T := by
  obtain ⟨e⟩ : Nonempty (X ↪ Fin (2^B)) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  exact ⟨⟨e ∘ f,fun hi hj h ↦ congrArg e (he hi hj (e.injective h))⟩,
    fun h ↦ e.injective h⟩

theorem join {ι : Type} [Fintype ι] {b : ι → ℕ} (r : ∀ i, Record α (b i))
    (hb : ∑ i, b i ≤ B) :
    ∃ R : Record α B, ∀ {S T}, R.key S = R.key T → ∀ i, (r i).key S = (r i).key T := by
  classical
  have hc : Fintype.card (∀ i, Fin (2^b i)) ≤ 2^B := by
    simp only [Fintype.card_pi,Fintype.card_fin,prod_pow_eq_pow_sum]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hb
  obtain ⟨R,hR⟩ := pack (fun S i ↦ (r i).key S)
    (fun hi hj h ↦ funext fun i ↦ (r i).step hi hj (congrFun h i)) hc
  exact ⟨R,fun h ↦ congrFun (hR h)⟩

theorem bucket {β : Type} [DecidableEq β] (P : Finset α) (g : α → β) (K v : ℕ)
    (hv : P.card+1 ≤ 2^v) :
    ∃ r : Record α (v + (2*K*Nat.clog 2 ((P.image g).card+3)+1)),
      ∀ {S T}, r.key S = r.key T →
        (S ∩ P).card = (T ∩ P).card ∧
        ((S ∩ P).card ≤ K → Sparse.counts g (S ∩ P) = Sparse.counts g (T ∩ P)) := by
  classical
  let h : α → Option ↥(P.image g) :=
    fun i ↦ if hi : i ∈ P then some ⟨g i,mem_image_of_mem g hi⟩ else none
  obtain ⟨p,hp,hu,w,hw⟩ := Sparse.code K h
  let : NeZero p := ⟨hp.ne'⟩
  let f (S : Finset α) : Fin (P.card+1) × ZMod p :=
    (⟨(S ∩ P).card,Nat.lt_succ_of_le (card_le_card inter_subset_right)⟩,
      ∑ i ∈ S ∩ P, w (h i))
  have hf : ∀ {S T : Finset α} {i}, i ∈ S → i ∈ T → f S = f T →
      f (S.erase i) = f (T.erase i) := by
    intro S T i hi hj he
    have hc : (S ∩ P).card = (T ∩ P).card := congrArg (fun x ↦ x.1.val) he
    have hs : ∑ j ∈ S ∩ P, w (h j) = ∑ j ∈ T ∩ P, w (h j) := congrArg Prod.snd he
    have er (U : Finset α) : U.erase i ∩ P = (U ∩ P).erase i := by ext; simp
    by_cases hP : i ∈ P
    · have ha := mem_inter.mpr ⟨hi,hP⟩
      have hb := mem_inter.mpr ⟨hj,hP⟩
      refine Prod.ext (Fin.ext ?_) ?_ <;> simp only [f,er,card_erase_of_mem ha,
        card_erase_of_mem hb,hc,sum_erase_eq_sub ha,sum_erase_eq_sub hb,hs]
    · simpa only [f,er,erase_eq_of_notMem (show i ∉ S ∩ P by simp [hP]),
        erase_eq_of_notMem (show i ∉ T ∩ P by simp [hP])] using he
  have hb : Fintype.card (Fin (P.card+1) × ZMod p) ≤
      2^(v + (2*K*Nat.clog 2 ((P.image g).card+3)+1)) := by
    rw [Fintype.card_prod,Fintype.card_fin,ZMod.card,pow_add]
    exact Nat.mul_le_mul hv (by simpa [Nat.add_assoc] using hu)
  obtain ⟨r,hr⟩ := pack f hf hb
  refine ⟨r,?_⟩
  intro S T he
  have hc : (S ∩ P).card = (T ∩ P).card := congrArg (fun x ↦ x.1.val) (hr he)
  refine ⟨hc,fun hK ↦ ?_⟩
  have hd := hw (S ∩ P) (T ∩ P) hK (hc ▸ hK) (congrArg Prod.snd (hr he))
  funext b
  by_cases hm : b ∈ P.image g
  · have hs (U : Finset α) :
        Sparse.counts h (U ∩ P) (some ⟨b,hm⟩) = Sparse.counts g (U ∩ P) b := by
      unfold Sparse.counts
      refine congrArg card (filter_congr fun i hi ↦ ?_)
      simp [h,(mem_inter.mp hi).2,Subtype.ext_iff]
    simpa only [hs] using congrFun hd (some ⟨b,hm⟩)
  · have hs (U : Finset α) : Sparse.counts g (U ∩ P) b = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hu,rfl⟩ := mem_filter.mp hi
      exact hm (mem_image_of_mem _ (mem_inter.mp hu).2)
    rw [hs,hs]

end Record

end Phase

end ProphetSeparation.Online

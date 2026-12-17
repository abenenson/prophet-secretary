module

public import ProphetSeparation.Online.Phase.Book
public import ProphetSeparation.Online.Fixed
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


variable {n b l W : ℕ}

namespace Record

variable (R : Record (Fin n) b)

def after (k : Key b) (i : Fin n) : Key b :=
  R.key ((Classical.epsilon (fun S ↦ i ∈ S ∧ R.key S = k)).erase i)

theorem after_eq {S} {i : Fin n} (hi : i ∈ S) :
    R.after (R.key S) i = R.key (S.erase i) := by
  obtain ⟨h1,h2⟩ := Classical.epsilon_spec
    (show ∃ T, i ∈ T ∧ R.key T = R.key S from ⟨S,hi,rfl⟩)
  exact R.step h1 hi h2

end Record

namespace Market
open WidthBarrier
open scoped Classical

variable (m : Market n) (R : Phase.Record (Fin n) b) (q : Fin l → ℝ)
variable (B : Book n b l) (enc : Tag l × Key b ↪ Fin W)

def move (r : ℕ) (y : Fin W) (i : Fin n) (v : ℝ) : Option (Fin W) :=
  let z := Function.invFun enc y
  let a := menu B (n-r) z.2 z.1
  if m.accepted q a i v then none else some (enc (mode a,R.after z.2 i))

/-- Both the sufficient statistic and the mode remembering an exercised
floor occupy writable memory. The test sees the rank, identity and offer. -/
def controller : Controller n 0 W where
  K := ∅
  budget := by simp
  init := enc (none,R.key univ)
  step r y _ i _ v := m.move R q B enc r y i v
  borel := by
    intro r y i u
    let z := Function.invFun enc y
    let a := menu B (n-r) z.2 z.1
    let H := {x : WidthBarrier.Record n × ℝ × ℝ | m.accepted q a i x.2.2}
    have hh : MeasurableSet H := by
      unfold H
      have hm : Measurable (fun x : WidthBarrier.Record n × ℝ × ℝ ↦ x.2.2) :=
        measurable_snd.comp measurable_snd
      cases a with
      | inl f => exact hm measurableSet_Ioi
      | inr j => exact hm measurableSet_Ici
    let v := enc (mode a,R.after z.2 i)
    have he : {x : WidthBarrier.Record n × ℝ × ℝ | m.move R q B enc r y i x.2.2 = u} =
        (H ∩ { _x | none = u}) ∪ (Hᶜ ∩ { _x | some v = u}) := by
      ext x
      change (if m.accepted q a i x.2.2 then none else some v) = u ↔ _
      simp only [H,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_union,Set.mem_compl_iff]
      split <;> grind
    rw [he]
    exact (hh.inter (by simp)).union (hh.compl.inter (by simp))

private theorem length (d : ℕ → ℝ) (h : History n) :
    (stamp d h).length = h.length := by
  induction h with
  | nil => rfl
  | cons a h ih => obtain ⟨i,v⟩ := a; simp [stamp,ih]

private theorem fixed (d : ℕ → ℝ) (t : ℕ) (S : Finset (Fin n)) (h : History n)
    (y : Tag l) (ht : h.length + t = n) (hs : S.card = t)
    (hy : (m.controller R q B enc).state none (stamp d h) = some (enc (y,R.key S))) :
    play m.I (fixedDates (m.controller R q B enc) none d) t S h = m.run R q B t S y := by
  induction t generalizing S h y with
  | zero => rfl
  | succ t ih =>
    let C := m.controller R q B enc
    let a := menu B (t+1) (R.key S) y
    have he (i : Fin n) (hi : i ∈ S) (v : ℝ) :
        C.state none (stamp d ((i,v)::h)) =
          if m.accepted q a i v then none else some (enc (mode a,R.key (S.erase i))) := by
      rw [stamp,Controller.state,hy,length]
      change m.move R q B enc h.length (enc (y,R.key S)) i v = _
      unfold move
      rw [Function.leftInverse_invFun enc.injective _,show n-h.length=t+1 by omega]
      dsimp only
      rw [R.after_eq hi]
    rw [play,nextMean,run]
    rw [expect_eq_sum_div_card]
    congr 1
    refine sum_congr rfl fun i hi ↦ sum_congr rfl fun v _ ↦ ?_
    apply congrArg ((m.I i).mass v * ·)
    have hπ : fixedDates C none d h i v =
        (C.state none (stamp d ((i,v)::h))).isNone := rfl
    dsimp only
    rw [hπ,he i hi]
    change (if (if m.accepted q a i v then none else
      some (enc (mode a,R.key (S.erase i)))).isNone then v else _) =
        if m.accepted q a i v then v else _
    by_cases ha : m.accepted q a i v
    · simp [ha]
    · simp only [ite_eq_right ha,Option.isNone_some,Bool.false_eq_true,↓reduceIte]
      exact ih _ _ _ (by simp;omega) (by rw [card_erase_of_mem hi,hs];simp)
        ((he i hi v).trans (ite_eq_right ha))

theorem implement (hw : (l+1)*2^b ≤ W) :
    ∃ C : Controller n 0 W, C.dateFree ∧
      C.reward (General.embed m.I) none = m.earn R q B n univ*m.o := by
  obtain ⟨e⟩ : Nonempty (Tag l × Key b ↪ Fin W) := Function.Embedding.nonempty_of_card_le
    (by simpa [Fintype.card_prod,Tag,Key])
  refine ⟨m.controller R q B e, fun _ _ _ _ _ _ _ _ _ ↦ rfl,
    Controller.reward_eq_of_fixed_dates _ _ _ fun d ↦ ?_⟩
  rw [Six.reward_embed,earn,div_mul_cancel₀ _ m.pos.ne']
  exact m.fixed R q B e d n univ [] none (by simp) (by simp) rfl

end Market

end Phase

end ProphetSeparation.Online

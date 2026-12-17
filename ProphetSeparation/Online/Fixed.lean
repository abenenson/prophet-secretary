module

public import ProphetSeparation.Online.Collision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace ProphetSeparation.Online.Six
open WidthBarrier Finset

variable {s : ℕ} (C : Controller 6 0 s) (d : ℕ → ℝ)

def act (r : ℕ) (y : Fin s) (i : Label) (v : ℝ) :=
  C.step r y (record ∅ []) i (d r) v

/-- Continue on every failure, supplying an arbitrary successor for a stop
at zero. Take every unit. Both replacements weakly improve reward. -/
def normalize : Plan s where
  update r y i := (act C d r y i 0).getD y
  take r y := (act C d r y 5 (5/8)).isNone

def Normal : Prop :=
  ∀ r y i, act C d r y i 1 = none ∧ act C d r y i 0 ≠ none

private theorem blank (h : List (Timed 6)) :
    record (visible C none) h = record ∅ [] := by
  have hK := card_eq_zero.mp (Nat.eq_zero_of_le_zero C.budget)
  induction h with
  | nil => rfl
  | cons a h ih =>
    obtain ⟨i,t,v⟩ := a
    funext j
    simp [record,visible,hK] at ih ⊢
    exact congrFun ih j

private theorem state_cons (h : History 6) (y : Fin s)
    (he : C.state none (stamp d h) = some y) (i : Label) (v : ℝ) :
    C.state none (stamp d ((i,v)::h)) = act C d h.length y i v := by
  have hl : (stamp d h).length = h.length := by
    clear he
    induction h with
    | nil => rfl
    | cons a h ih => obtain ⟨j,w⟩ := a; simp [stamp,ih]
  rw [stamp,Controller.state,hl,blank,he]
  rfl

private def cmp (a b : ℝ) := a ≤ b ∧ (Normal C d → a = b)

private theorem compare_fixed (k : ℕ) (S : Pool) (h : History 6) (y : Fin s)
    (hs : S.card = k) (hl : h.length + k = 6)
    (hy : C.state none (stamp d h) = some y) :
    cmp C d (play game (fixedDates C none d) k S h) (W (normalize C d) k S y) := by
  induction k generalizing S h y with
  | zero => exact ⟨le_rfl,fun _ ↦ rfl⟩
  | succ k ih =>
    let π := fixedDates C none d
    let p := normalize C d
    let r := 5-k
    have hr : h.length = r := by unfold r; omega
    let f := fun (i : Label) (v : ℝ) ↦
      if π h i v then v else play game π k (S.erase i) ((i,v)::h)
    let w := fun i ↦ W p k (S.erase i) (p.update r y i)
    have eq (i : Label) (v : ℝ) : π h i v = (act C d r y i v).isNone := by
      unfold π fixedDates Controller.policy
      rw [← hr]
      exact congrArg Option.isNone (state_cons C d h y hy i v)
    have hstep (i : Label) (hi : i ∈ S) (v : ℝ) (z : Fin s)
        (hz : act C d r y i v = some z) :
        cmp C d (f i v) (W p k (S.erase i) z) := by
      simp only [f,eq,hz,Option.isNone_some,Bool.false_eq_true,↓reduceIte]
      exact ih _ _ _ (by rw [card_erase_of_mem hi,hs]; rfl)
        (by simp; omega) ((state_cons C d h y hy i v).trans (hr.symm ▸ hz))
    have step (i : Label) (hi : i ∈ S) :
        cmp C d ((game i).mean (f i)) (branch p k S y i (w i)) := by
      have hz : cmp C d (f i 0) (w i) := by
        cases h₀ : act C d r y i 0 with
        | none =>
          have hf : f i 0 = 0 := by simp [f,eq,h₀]
          exact ⟨hf.le.trans (W_nonneg _ _ _ _),fun hn ↦ ((hn r y i).2 h₀).elim⟩
        | some z =>
          have hw : w i = W p k (S.erase i) z := by simp [w,p,normalize,h₀]
          rw [hw]
          exact hstep i hi 0 z h₀
      rw [offer]
      by_cases hp : i = 5
      · subst i
        have hq : ¬(5:Label).val < 3 := by decide
        simp only [ite_eq_right hq,ite_true,mean_sure,branch]
        change cmp _ _ _ (if (act C d r y 5 (5/8)).isNone then 5/8 else _)
        cases h₀ : act C d r y 5 (5/8) with
        | none =>
          simp [cmp,f,eq,h₀]
        | some z =>
          have hw := no_probe p k (S.erase 5) z (by rw [card_erase_of_mem hi,hs]; rfl)
            (notMem_erase _ _)
          simpa only [hw,Option.isNone_some,Bool.false_eq_true,↓reduceIte]
            using hstep 5 hi _ z h₀
      by_cases hc : i.val < 3
      · have ho : cmp C d (f i 1) 1 := by
          refine ⟨?_,fun hn ↦ by simp [f,eq,(hn r y i).1]⟩
          unfold f
          split
          · exact le_rfl
          · refine (play_le_bellman game _ _ _ _).trans ?_
            rw [bellman_eq _ _ (by rw [card_erase_of_mem hi,hs]; rfl)]
            exact (bounds _).2
        simp only [ite_eq_left hc,mean_coin,branch,ite_eq_right hp]
        exact ⟨by linarith only [hz.1,ho.1],fun hn ↦ by rw [hz.2 hn,ho.2 hn]⟩
      · simpa only [ite_eq_right hc,ite_eq_right hp,mean_sure,branch] using hz
    rw [play,nextMean,W]
    exact ⟨div_le_div_of_nonneg_right (sum_le_sum fun i hi ↦ (step i hi).1) (by positivity),
      fun hn ↦ congrArg (· / (S.card:ℝ)) (sum_congr rfl fun i hi ↦ (step i hi).2 hn)⟩

theorem reward_embed {n : ℕ} (J : Instance n) (π : Policy n) :
    General.reward (General.embed J) π = reward J π := by
  suffices ∀ t S h, General.play (General.embed J) π t S h = play J π t S h from this n _ _
  intro t
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro S h
    rw [General.play,General.nextMean,play,nextMean]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [ih]
    exact (General.atomic_represents (J i)).integral _

theorem fixed_reward :
    let R := General.reward (General.embed game) (fixedDates C none d)
    let B := W (normalize C d) 6 univ C.init
    R ≤ B ∧ (Normal C d → R = B) := by
  rw [reward_embed]
  exact compare_fixed C d 6 univ [] C.init (by simp) rfl rfl

end ProphetSeparation.Online.Six

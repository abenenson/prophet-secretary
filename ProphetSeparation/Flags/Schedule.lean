module

public import ProphetSeparation.Flags.Tested
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing dummy offers with a single schedule

A scalar affine functional evaluates the reward vector after a common
prefix. At a random real/dummy choice its value is an average of two
scalars. Choose a better branch and recurse with the composed functional.
The schedule obtained this way is fixed before any offers are observed.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Flags.Board
open Finset
variable {N : ℕ} (b : Board N)

/-- Expected next real step if the padded clock reads t. -/
def advance (t : ℕ) (Z : Vec N) : Vec N := fun H ↦ b.realSum t Z H / H.card

/-- Schedule indexed by zero-based real arrival position. -/
def run (σ : ℕ → ℕ) : ℕ → Vec N
  | 0 => fun _ ↦ 0
  | r+1 => b.advance (σ 0) (run (fun j ↦ σ (j+1)) r)

private def blend (p : ℝ) (X Y : Vec N) : Vec N := fun H ↦ p*X H+(1-p)*Y H

private structure Test (r : ℕ) (f : Vec N → ℝ) : Prop where
  eqn : ∀ X Y, (∀ H : Finset (Fin N), H.card = r → X H = Y H) → f X = f Y
  affine : ∀ p X Y, f (blend p X Y) = p*f X + (1-p)*f Y

private theorem compose {f : Vec N → ℝ} {r : ℕ} (h : Test (r+1) f) (t : ℕ) :
    Test r (fun Z ↦ f (b.advance t Z)) := by
  constructor
  · intro X Y hxy
    refine h.eqn _ _ fun H hH ↦ ?_
    unfold advance realSum
    congr 1
    exact sum_congr rfl fun i hi ↦ by rw [hxy _ (by rw [card_erase_of_mem hi,hH]; rfl)]
  · intro p X Y
    rw [← h.affine]
    apply congrArg f
    funext H
    unfold advance realSum blend
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_sum, mul_sum, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ ↦ by ring

private theorem empty (t : ℕ) : b.W t ∅ = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [W,realSum,ih]

private theorem fork (t r : ℕ) (hr : r ≤ t) (f : Vec N → ℝ) (h : Test (r+1) f) :
    let p := ((r:ℝ)+1)/((t:ℝ)+1)
    f (b.W (t+1)) = p*f (b.advance (t+1) (b.W t)) + (1-p)*f (b.W t) := by
  intro p
  rw [← h.affine]
  apply h.eqn
  intro H hH
  dsimp only [blend,advance,p]
  rw [W,hH,Nat.cast_sub (Nat.succ_le_succ hr),Nat.cast_succ,Nat.cast_succ]
  field_simp

private theorem select (t r : ℕ) (hr : r ≤ t) (f : Vec N → ℝ) (h : Test r f) :
    ∃ σ, f (b.W t) ≤ f (b.run σ r) := by
  induction t generalizing r f with
  | zero =>
    have : r = 0 := by omega
    subst r
    exact ⟨fun _ ↦ 0,le_rfl⟩
  | succ t ih =>
    cases r with
    | zero =>
      refine ⟨fun _ ↦ 0,(h.eqn _ _ ?_).le⟩
      intro H hH
      rw [card_eq_zero.mp hH,empty]
      rfl
    | succ r =>
      have hl := Nat.le_of_succ_le_succ hr
      have he := b.fork t r hl f h
      dsimp only at he
      by_cases hx : f (b.W (t+1)) ≤ f (b.advance (t+1) (b.W t))
      · obtain ⟨σ,hσ⟩ := ih r hl _ (b.compose h (t+1))
        refine ⟨fun j ↦ match j with | 0 => t+1 | j+1 => σ j, ?_⟩
        rw [run]
        exact hx.trans hσ
      · have ht : r < t := hl.lt_of_ne (by
          intro e
          have he' := he
          rw [e,div_self (by positivity),one_mul,sub_self,zero_mul,add_zero] at he'
          exact hx he'.le)
        obtain ⟨σ,hσ⟩ := ih (r+1) ht f h
        refine ⟨σ, le_trans ?_ hσ⟩
        have hp' : 0 ≤ 1-((r:ℝ)+1)/((t:ℝ)+1) :=
          sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast hr))
        by_contra! hlt
        linarith only [he, mul_pos (show 0 < ((r:ℝ)+1)/((t:ℝ)+1) by positivity)
          (sub_pos.mpr (lt_of_not_ge hx)), mul_nonneg hp' (sub_nonneg.mpr hlt.le)]

/-- A single schedule suffices, even though the sets left at each
real arrival are hidden from the policy. -/
theorem schedule : ∃ σ, b.W N b.R ≤ b.run σ b.R.card b.R := by
  exact b.select N b.R.card (card_le_univ _ |>.trans_eq (Fintype.card_fin _)) (fun X ↦ X b.R)
    ⟨fun _ _ h ↦ h _ rfl, fun _ _ _ ↦ rfl⟩

end ProphetSeparation.Flags.Board

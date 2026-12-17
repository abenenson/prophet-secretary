module

public import ProphetSeparation.Online.Phase.Energy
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


variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] {t : ℕ}

/-- The negative term pays for the one-step variance with the mean
increase of the phase table. -/
def risk (t : ℕ) (τ c : ℝ) (V U D : Finset α → ℝ) :=
  (𝔼 S ∈ slice α t, (V S - U S)^2) + cost t c D / 64 - 10*τ*(𝔼 S ∈ slice α t, U S)

namespace Reset

def table (g : α → β) (z : ℝ) (U : Finset α → ℝ) (S : Finset α) :=
  max z (Group.project g U S)

def loss (g : α → β) (z : ℝ) (U D F : Finset α → ℝ) (S : Finset α) :=
  if Group.project g U S < z then F S else max (D S + (Group.project g U S - U S)) 0

private theorem point {z u m V U D F C : ℝ} :
    let Z := max z u
    let a := max z m
    let E := if u < z then F else max (D+(u-U)) 0
    let A := if u < z then -2*(a-Z) else -2*(a-Z)+C/32
    (V-Z)^2+E^2/64 ≤
      (V-U)^2+(D^2+(D-C)^2/20)/64 + 2*(V-a)^2 +
      F^2/64 + A*(Z-U) := by
  dsimp
  have h := sq_nonneg (2*(V-max z m) + (max z u-U))
  by_cases he : u < z
  · rw [ite_eq_left he,ite_eq_left he]
    linarith only [h,sq_nonneg (D-C),sq_nonneg D,sq_nonneg (max z u-U)]
  · rw [ite_eq_right he,ite_eq_right he,max_eq_right (le_of_not_gt he)]
    rw [max_eq_right (le_of_not_gt he)] at h
    have hl : (max (D+(u-U)) 0)^2 ≤ (D+(u-U))^2 := by
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    linarith only [hl,h,sq_nonneg (D-C-20*(u-U)),sq_nonneg (u-U),sq_nonneg F]

omit [Fintype α] in
private theorem floor_approx {s : Finset α} (hs : s.Nonempty) (V F : α → ℝ)
    (z : ℝ) (hf : ∀ S ∈ s, z-V S ≤ F S) :
    (𝔼 S ∈ s, (V S - max z (𝔼 T ∈ s, V T))^2) ≤ varOn s V + (𝔼 S ∈ s, F S^2) := by
  by_cases h : z ≤ (𝔼 S ∈ s, V S)
  · rw [max_eq_right h]
    exact le_add_of_nonneg_right (expect_nonneg fun _ _ ↦ sq_nonneg _)
  have hu := expect_le_expect hf
  rw [expect_sub_distrib,expect_const hs] at hu
  have ht := (pow_le_pow_left₀ (sub_nonneg.mpr (le_of_not_ge h)) hu 2).trans (sq_expect _ hs F)
  rw [max_eq_left (le_of_not_ge h),variance_eq _ hs]
  simp only [sub_sq,expect_add_distrib,expect_sub_distrib,← expect_mul,← mul_expect,
    expect_const hs]
  linarith

omit [Fintype α] in
private theorem local_bound {s : Finset α} (hs : s.Nonempty) (V U D F : α → ℝ)
    {z C τ : ℝ} (ht : 0 ≤ τ) (hf : ∀ S ∈ s, z-V S ≤ F S) :
    let u := 𝔼 S ∈ s, U S
    let Z := max z u
    let E := fun S ↦ if u < z then F S else max (D S+(u-U S)) 0
    (𝔼 S ∈ s, ((V S-Z)^2 + E S^2/64 - 10*τ*Z)) ≤
      (𝔼 S ∈ s, ((V S-U S)^2 + (D S^2+(D S-C)^2/20)/64 - 10*τ*U S + 3*F S^2)) +
      2*varOn s V := by
  intro u Z E
  let a := max z (𝔼 S ∈ s, V S)
  let A := if u < z then -2*(a-Z) else -2*(a-Z)+C/32
  have hA : A*(Z-u) ≤ 0 := by
    unfold A Z
    split
    next h => rw [max_eq_left h.le]
              exact mul_nonpos_of_nonpos_of_nonneg (by linarith [show z ≤ a from le_max_left ..])
                (by linarith)
    next h => rw [max_eq_right (le_of_not_gt h)]; simp
  have hmean := expect_le_expect (s := s) fun S _ ↦
    point (V := V S) (z := z) (u := u) (m := 𝔼 R ∈ s, V R)
      (F := F S) (C := C) (U := U S) (D := D S)
  have hd : 10*τ*u ≤ 10*τ*Z := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hh := floor_approx hs V F z hf
  dsimp only [E,A,a,Z,u] at *
  simp only [expect_add_distrib,expect_sub_distrib,← expect_div,← mul_expect,expect_const hs] at hmean ⊢
  linarith only [hmean,hA,hd,hh,expect_nonneg (s := s) fun S _ ↦ sq_nonneg (F S)]


/-- Project onto counts, with the option of exercising the current floor
before any subsequent overflow decision. F bounds the loss in realizing
the floor on the remaining set. -/
theorem bound (g : α → β) (V U D F A : Finset α → ℝ) {z τ : ℝ}
    (ht : 0 ≤ τ) (hf : ∀ S ∈ slice α t, z - V S ≤ F S)
    (ha : ∀ S ∈ slice α t, varOn (Group.fiber g S) V ≤ Group.project g A S) :
    risk t τ 0 V (table g z U) (loss g z U D F) ≤ risk t τ (1/20) V U D +
      3*(𝔼 S ∈ slice α t, F S^2) + 2*(𝔼 S ∈ slice α t, A S) := by
  let C := 𝔼 S ∈ slice α t, D S
  let f (S) := (V S - table g z U S)^2 + (loss g z U D F S)^2/64 - 10*τ*table g z U S
  let a (S) := (V S - U S)^2 + (D S^2+(D S-C)^2/20)/64 - 10*τ*U S + 3*F S^2 + 2*A S
  have h : (𝔼 S ∈ slice α t, f S) ≤ 𝔼 S ∈ slice α t, a S := by
    refine Group.reduce (g := g) fun S hs ↦ ?_
    have hF (T) (hT : T ∈ Group.fiber g S) : z-V T ≤ F T :=
      hf T (mem_slice.mpr ((Group.card_eq (Group.mem_fiber.mp hT)).trans (mem_slice.mp hs)))
    have hx := local_bound (Group.ne g S) V U D F (C := C) ht hF
    have hu := le_trans hx (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ha S hs)
      (by norm_num : (0:ℝ) ≤ 2)))
    refine le_trans (le_of_eq (expect_congr rfl ?_)) (hu.trans_eq ?_)
    · intro T hT
      unfold f loss table
      rw [Group.project_eq U (Group.mem_fiber.mp hT)]
      rfl
    · unfold Group.project a
      rw [mul_expect,← expect_add_distrib]
  unfold f a C at h
  simp only [expect_add_distrib,expect_sub_distrib,← expect_div,← mul_expect] at h
  unfold risk cost varOn
  linarith only [h]

end Reset

/-- Rejecting the suffix on overflow loses at most a bounded payment
times the probability of overflow. No conditioning on play is needed. -/
theorem truncate {V Z Y : Finset α → ℝ} {c τ B ξ : ℝ} (ht : 0 ≤ τ) (hb : 0 ≤ B)
    (hv : ∀ S ∈ slice α t, V S ∈ Set.Icc (0:ℝ) 4) (hz : ∀ S ∈ slice α t, Z S ≤ B)
    (p : Finset α → Prop) [DecidablePred p]
    (hp : (𝔼 S ∈ slice α t, if p S then (0:ℝ) else 1) ≤ ξ) :
    risk t τ c V (fun S ↦ if p S then Z S else 0) Y ≤
      risk t τ c V Z Y + (16+10*τ*B)*ξ := by
  let U (S : Finset α) := if p S then Z S else 0
  have h (S) (hs : S ∈ slice α t) :
      (V S - U S)^2 - 10*τ*U S ≤ (V S - Z S)^2 - 10*τ*Z S +
        (16+10*τ*B)*(if p S then 0 else 1) := by
    unfold U
    split
    · simp
    · nlinarith only [(hv S hs).1,(hv S hs).2,sq_nonneg (V S-Z S),
        mul_le_mul_of_nonneg_left (hz S hs) ht]
  have he := expect_le_expect h
  rw [expect_sub_distrib,← mul_expect,expect_add_distrib,expect_sub_distrib,← mul_expect,
    ← mul_expect] at he
  unfold risk
  unfold U at he
  linarith only [he,mul_le_mul_of_nonneg_left hp (show 0 ≤ 16+10*τ*B by positivity)]


end Phase

end ProphetSeparation.Online

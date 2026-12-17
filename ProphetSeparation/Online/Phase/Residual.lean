module

public import ProphetSeparation.Online.Phase.Market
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


variable {n : ℕ} {β : Type} [Fintype β] [DecidableEq β] {t : ℕ}
variable {g : Fin n → β} {z B τ : ℝ} {Y : Finset (Fin n) → ℝ}

def stable (g : Fin n → β) (Y : Finset (Fin n) → ℝ) :=
  ∀ {S T}, Sparse.counts g S = Sparse.counts g T → Y S = Y T

namespace Market

variable (m : Market n)

def close (g : Fin n → β) (z B τ : ℝ) :=
  ∀ i j, g i = g j → ∀ x ∈ Set.Icc z B, m.G i x - m.G j x ≤ τ

def next (g : Fin n → β) (Y : Finset (Fin n) → ℝ) :=
  Group.project g (m.bell Y)

def extra (Y : Finset (Fin n) → ℝ) (S : Finset (Fin n)) (i : Fin n) :=
  m.G i (Y (S.erase i))

theorem next_stable : stable g (m.next g Y) := fun h ↦ Group.project_eq _ h

theorem split_bell (S : Finset (Fin n)) :
    m.bell Y S = down (liftChild Y) S + down (m.extra Y) S :=
  expect_add_distrib _ _ _

omit [Fintype β] in
private theorem replace_counts {S : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ S) (hj : j ∉ S) (he : g i = g j) :
    Sparse.counts g S = Sparse.counts g (insert j (S.erase i)) := by
  have hn : j ∉ S.erase i := fun h ↦ hj (mem_of_mem_erase h)
  funext b
  unfold Sparse.counts
  rw [filter_insert,filter_erase]
  by_cases h : g i = b
  · have hi' : i ∈ S.filter (fun x ↦ g x = b) := mem_filter.mpr ⟨hi,h⟩
    rw [ite_eq_left (he.symm.trans h),card_insert_of_notMem,card_erase_add_one hi']
    exact fun hh ↦ hj (mem_filter.mp (mem_of_mem_erase hh)).1
  · simp [← he,h]

private theorem exchange (hy : stable g Y)
    {S : Finset (Fin n)} {i j : Fin n} (hi : i ∈ S) (hj : j ∉ S) (he : g i = g j) :
    let U := insert j (S.erase i)
    S.card * (m.bell Y S - m.bell Y U) = m.extra Y S i - m.extra Y U j := by
  intro U
  have hc : Sparse.counts g S = Sparse.counts g U := replace_counts hi hj he
  have hn : j ∉ S.erase i := fun h ↦ hj (mem_of_mem_erase h)
  have hu : U.erase j = S.erase i := erase_insert hn
  have hh : (∑ l ∈ S.erase i, m.update Y S l) = ∑ l ∈ U.erase j, m.update Y U l := by
    rw [hu]
    exact sum_congr rfl fun l hl ↦ congrArg (m.step l) (hy (Group.erase hc
      (mem_of_mem_erase hl) (mem_insert_of_mem hl) rfl))
  rw [mul_sub,bell,down,down,card_mul_expect,Group.card_eq hc,card_mul_expect,
    ← add_sum_erase _ _ hi,← add_sum_erase U _ (mem_insert_self j _),hh]
  simp only [update,step,extra,hu]
  ring

theorem group_error (hy : stable g Y) (hz : 0 ≤ z) (ht : 0 ≤ τ) (hc : m.close g z B τ)
    (hb : ∀ S ∈ slice (Fin n) t, Y S ∈ Set.Icc z B)
    {P : Finset (Fin n)} (hp : P ∈ slice (Fin n) (t+1)) :
    varOn (Group.fiber g P) (m.bell Y) ≤ Group.project g
      (fun S ↦ (τ/((t:ℝ)+1))* down (m.extra Y) S) P := by
  have hv (S) (hs : S ∈ Group.fiber g P) : S.card = t+1 :=
    (Group.card_eq (Group.mem_fiber.mp hs)).trans (mem_slice.mp hp)
  have he (S) (hs : S ∈ Group.fiber g P) (i) (hi : i ∈ S) :
      Y (S.erase i) ∈ Set.Icc z B := hb _ (by rw [mem_slice,card_erase_of_mem hi,hv S hs];simp)
  let T := (t:ℝ)+1
  have ho : 0 < T := by unfold T; positivity
  refine le_trans (Group.variance g P _ (fun S i ↦ τ * m.extra Y S i / T^2) ?_ ?_) ?_
  · intro S hs i hi
    exact div_nonneg (mul_nonneg ht (m.G_mem i (hz.trans (he S hs i hi).1)).1) (sq_nonneg _)
  · intro S hs i hi j hj hg U
    have hr : U.erase j = S.erase i := erase_insert (fun h ↦ hj (mem_of_mem_erase h))
    have hd : T * (m.bell Y S - m.bell Y U) = m.extra Y S i - m.extra Y U j := by
      have hh := m.exchange hy hi hj hg
      dsimp only at hh
      rw [hv _ hs,Nat.cast_succ] at hh
      exact hh
    rw [← add_div,le_div_iff₀ (sq_pos_of_pos ho),mul_comm,← mul_pow,hd]
    unfold extra
    rw [hr]
    have hx := he S hs i hi
    have hp' := hz.trans hx.1
    have up := hc i j hg _ hx
    have dn := hc j i hg.symm _ hx
    linarith only [mul_le_mul_of_nonneg_right up (m.G_mem i hp').1,
      mul_le_mul_of_nonneg_right dn (m.G_mem j hp').1]
  · apply expect_le_expect
    intro S hs
    rw [← sum_div,← mul_sum,down,expect_eq_sum_div_card,hv _ hs,Nat.cast_succ]
    unfold T
    exact le_of_eq (by field_simp)


def resid (g : Fin n → β) (Y : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :=
  m.bell Y S - m.next g Y S

theorem centered : (𝔼 S ∈ slice (Fin n) t, m.resid g Y S) = 0 := by
  simp only [resid,next,expect_sub_distrib,Group.average,sub_self]

theorem residual_bound (htn : t < n) (hy : stable g Y) (hz : 0 ≤ z) (ht : 0 ≤ τ)
    (hc : m.close g z B τ) (hb : ∀ S ∈ slice (Fin n) t, Y S ∈ Set.Icc z B) :
    ((t:ℝ)+1)*(𝔼 S ∈ slice (Fin n) (t+1), m.resid g Y S^2) ≤
      τ*((𝔼 S ∈ slice (Fin n) (t+1), m.next g Y S) - (𝔼 S ∈ slice (Fin n) t, Y S)) := by
  have hh : (𝔼 S ∈ slice (Fin n) (t+1), m.resid g Y S^2) ≤
      𝔼 S ∈ slice (Fin n) (t+1), τ/((t:ℝ)+1)*down (m.extra Y) S := by
    refine Group.reduce (g := g) fun S hs ↦ ?_
    refine le_trans (le_of_eq (expect_congr rfl ?_)) (m.group_error hy hz ht hc hb hs)
    intro T hT
    unfold resid next
    rw [Group.project_eq _ (Group.mem_fiber.mp hT)]
    rfl
  rw [← mul_expect] at hh
  unfold next
  rw [Group.average]
  simp_rw [split_bell]
  rw [expect_add_distrib,shrink_all (by simpa : t < Fintype.card (Fin n)),
    add_sub_cancel_left]
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (t:ℝ)+1)).trans_eq ?_
  field_simp

theorem next_range {u : ℝ} (hu : 1 ≤ u)
    (hb : ∀ S ∈ slice (Fin n) t, Y S ∈ Set.Icc z u)
    (g : Fin n → β) (S) (hs : S ∈ slice (Fin n) (t+1)) :
    m.next g Y S ∈ Set.Icc z (u+1/((t:ℝ)+1)) := by
  have h (R : Finset (Fin n)) (hr : R ∈ Group.fiber g S) :
      m.bell Y R ∈ Set.Icc z (u+1/((t:ℝ)+1)) := by
    have ht := (Group.card_eq (Group.mem_fiber.mp hr)).trans (mem_slice.mp hs)
    have hn : R.Nonempty := card_pos.mp (by omega)
    have hc (i) (hi : i ∈ R) := hb (R.erase i)
      (mem_slice.mpr (by rw [card_erase_of_mem hi,ht];simp))
    constructor
    · rw [← expect_const hn z]
      apply expect_le_expect
      intro i hi
      refine (hc i hi).1.trans ?_
      rw [update,step_eq,le_div_iff₀ m.pos]
      exact T_ge ..
    · refine (expect_le_expect (s := R) (fun i hi ↦ m.mono i (hc i hi).2)).trans ?_
      simp only [step,expect_add_distrib,expect_const hn]
      rw [expect_eq_sum_div_card,ht,Nat.cast_succ]
      apply add_le_add le_rfl
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (sum_le_sum fun i _ ↦ m.anti i hu).trans
        ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦
          (m.G_mem i zero_le_one).1).trans m.total_one)
  have hn := Group.ne g S
  exact ⟨(expect_const hn z).symm.le.trans (expect_le_expect fun R hr ↦ (h R hr).1),
    (expect_le_expect fun R hr ↦ (h R hr).2).trans_eq (expect_const hn _)⟩


def debt (g : Fin n → β) (Y D : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :=
  max (down (liftChild D) S - m.resid g Y S) 0

theorem risk_step (htn : t < n) (hy : stable g Y) (hz : 0 ≤ z) (ht : 0 ≤ τ)
    (hc : m.close g z B τ) (hb : ∀ S ∈ slice (Fin n) t, Y S ∈ Set.Icc z B)
    {D : Finset (Fin n) → ℝ} (hn : ∀ S ∈ slice (Fin n) t, 0 ≤ D S)
    {c c' : ℝ} (hw : c' ∈ Set.Icc (0:ℝ) 1)
    (hd : (c'-c)*(8*((t:ℝ)+1)+2) ≤ 1) :
    risk (t+1) τ c' m.V (m.next g Y) (m.debt g Y D) ≤ risk t τ c m.V Y D := by
  have hh : t < Fintype.card (Fin n) := by simpa
  have hr := m.centered (Y := Y) (g := g) (t := t+1)
  have hm : (𝔼 S ∈ slice (Fin n) (t+1), -m.resid g Y S) = 0 := by
    rw [expect_neg_distrib,hr,neg_zero]
  have h1 := backwards hh hn hm (X := m.debt g Y D) (fun _ _ ↦ by rw [debt,sub_eq_add_neg]) hw hd
  simp only [neg_sq] at h1
  let d (S) (i) := m.update m.V S i - m.update Y S i
  let X (S) := m.V S - Y S
  have h2 := energy (Y := X) (d := d) hh
    (fun S _ i _ ↦ m.step_diff i _ _) hr
  have he (S) : down d S + m.resid g Y S = m.V S - m.next g Y S := by
    unfold down d resid
    rw [expect_sub_distrib]
    change m.bell m.V S - m.bell Y S + _ = _
    rw [bell_eq];ring
  simp_rw [he] at h2
  have hu : 0 ≤ (𝔼 R ∈ slice (Fin n) t, X R^2) - (𝔼 S ∈ slice (Fin n) (t+1), down d S^2) :=
    nonneg_of_mul_nonneg_right ((var_nn _ _).trans
      (dissipation (Y := X) (d := d) hh (fun S _ i _ ↦ m.step_diff i _ _))) (by positivity)
  have hv := m.residual_bound htn hy hz ht hc hb
  have hn' : 0 ≤ (𝔼 S ∈ slice (Fin n) (t+1), m.resid g Y S^2) :=
    expect_nonneg fun _ _ ↦ sq_nonneg _
  unfold risk
  unfold X at hu h2
  linarith only [hu,hv,h1,h2,hn',mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hn']

end Market

end Phase

end ProphetSeparation.Online

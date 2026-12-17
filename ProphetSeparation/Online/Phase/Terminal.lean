module

public import ProphetSeparation.Online.Phase.Cut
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


namespace Market
variable {n t b l : ℕ} {η x A : ℝ} (m : Market n)
  {R : Record (Fin n) b} {q : Fin l → ℝ}

private theorem finish (a : Accuracy η) (ht : t ≤ n) (D : Finset (Fin n) → ℝ)
    (hd : ∀ S, 0 ≤ D S) (hr : m.realizes R q (fun _ ↦ True) t m.V D)
    (he : (𝔼 S ∈ slice (Fin n) t, D S^2) ≤ 50*η^2) :
    m.ready R q η t 2 (η^2) := by
  refine ⟨m.V,D,fun S _ ↦ ⟨(m.val_mem S).1,(m.val_mem S).2.trans (by norm_num)⟩,
    fun S _ ↦ hd S,hr,?_⟩
  have hn := slice_ne (α := Fin n) (t := t) (by simpa)
  have hp := mul_nonneg a.tol.le (expect_nonneg (s := slice (Fin n) t)
    (f := m.V) fun S _ ↦ (m.val_mem S).1)
  simp only [risk,cost,sub_self,zero_pow (by decide : 2 ≠ 0),expect_const hn,
    variance_eq _ hn D]
  linarith only [he,hp,sq_nonneg η,sq_nonneg (𝔼 S ∈ slice (Fin n) t, D S)]

private theorem singleton (a : Accuracy η) (ht : t ≤ n) (h : t ≤ 1) :
    m.ready R q η t 2 (η^2) := by
  refine m.finish a ht (fun _ ↦ 0) (fun _ ↦ le_rfl) ?_ (by simp;positivity)
  let B : Book n b l := fun _ _ ↦ .inl (fun _ ↦ 0)
  refine ⟨B,fun S hs _ ↦ ?_⟩
  have hh := mem_slice.mp hs
  rw [sub_zero]
  rcases show t = 0 ∨ t = 1 by omega with rfl|rfl
  · rw [card_eq_zero.mp hh];simp [earn,run,V,bestOf,bellman]
  · rw [m.row (R := R) (B := B) (t := 0) (f := fun _ ↦ 0) rfl,← m.bell_eq S,bell,down]
    apply le_of_eq
    refine expect_congr rfl fun i hi ↦ ?_
    have he : S.erase i = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem hi,hh])
    simp [update,he,earn,run,V,bestOf,bellman]

private theorem few_gains (a : Accuracy η) (ht : t ≤ n) (hx : 0 ≤ x)
    (ha : 1 ≤ A) (hh : m.tailSum x ≤ A) (hc : (t:ℝ)/n*A ≤ η^8) :
    (𝔼 S ∈ slice (Fin n) t, ∑ i ∈ S, m.G i x) ≤ 2*η^2 := by
  have hk : t ≤ (univ : Finset (Fin n)).card := by simpa
  rw [slice,expect_sample_sum hk (fun i ↦ m.G i x),expect_eq_sum_div_card,
    card_univ,Fintype.card_fin,← mul_div_assoc,← div_mul_eq_mul_div]
  have h := mul_le_mul_of_nonneg_left (show m.total x ≤ 2*A by
    linarith only [ha,hh,m.total_le hx]) (show 0 ≤ (t:ℝ)/n by positivity)
  unfold total at h
  linarith only [hc,h,pow_le_pow_of_le_one a.pos.le a.unit (by decide : 2 ≤ 8)]

private theorem few_misses (a : Accuracy η) (ht : t ≤ n) (hx : x ≤ 2)
    (hc : η^8 ≤ 3*((t:ℝ)/n)*A) (hg : x ≤ η ∨ A ≤ η^10 * m.tailSum (x-η)) :
    let z := max (x-η) 0
    (𝔼 S ∈ slice (Fin n) t, (z * m.miss z S)^2) ≤ 12*η^2 := by
  intro z
  by_cases hu : x ≤ η
  · have hz : z = 0 := max_eq_right (sub_nonpos.mpr hu)
    simp [hz];positivity
  have hg := hg.resolve_left hu
  have hp := a.pos
  have hz : z ≤ 2 := max_le (by linarith) (by norm_num)
  have hcount : m.tailSum (x-η) ≤ ∑ i, m.prob z i := by
    rw [show z = x-η from max_eq_left (sub_nonneg.mpr (le_of_not_ge hu))]
    exact Scan.count_le m.I _
  let v := (t:ℝ)/n * ∑ i, m.prob z i
  have hv : 1 ≤ 3*η^2*v := by
    apply le_of_mul_le_mul_left _ (show 0 < η^8 by positivity)
    have hu := mul_le_mul_of_nonneg_left
      (hg.trans (mul_le_mul_of_nonneg_left hcount (by positivity)))
      (show 0 ≤ 3*((t:ℝ)/n) by positivity)
    unfold v
    linarith only [hc,hu]
  have he : Real.exp (-v) ≤ 3*η^2 := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith only [hv,mul_le_mul_of_nonneg_left (Real.add_one_le_exp v) (sq_nonneg η),sq_nonneg η]
  have hk : t ≤ (univ : Finset (Fin n)).card := by simpa
  have hf := failed (card_pos.mp (by simpa using m.population)) hk (m.prob z)
    (fun i _ ↦ m.prob_mem z i)
  rw [card_univ,Fintype.card_fin] at hf
  refine (expect_le_expect (g := fun S ↦ 4 * m.miss z S) ?_).trans ?_
  · intro S _
    obtain ⟨hl,hu⟩ := m.miss_mem z S
    rw [mul_pow]
    exact mul_le_mul (by nlinarith [show 0 ≤ z from le_max_right ..])
      (by nlinarith) (sq_nonneg _) (by norm_num)
  · rw [← mul_expect]
    have hh : (𝔼 S ∈ slice (Fin n) t, m.miss z S) ≤ 3*η^2 := hf.trans he
    linarith only [hh]

/-- Finish immediately at a singleton. Otherwise use the last price from the
scan, charging both the excess above it and the chance of missing it. -/
theorem terminal (a : Accuracy η) (ht : t ≤ n) (hx : x ∈ Set.Icc (0:ℝ) 2)
    (ha : 1 ≤ A) (hh : m.tailSum x ≤ A) (hg : x ≤ η ∨ A ≤ η^10*m.tailSum (x-η))
    (hc : t ≤ 1 ∨ ((t:ℝ)/n * A ≤ η^8 ∧ η^8 ≤ 3*((t:ℝ)/n)*A))
    (j : Fin l) (hj : q j = max (x-η) 0) : m.ready R q η t 2 (η^2) := by
  rcases hc with h|⟨h,h'⟩
  · exact m.singleton a ht h
  let z := max (x-η) 0
  let F (S : Finset (Fin n)) := ∑ i ∈ S, m.G i x
  let D (S : Finset (Fin n)) := min 1 (F S) + η + z*m.miss z S
  have hf (S) : 0 ≤ F S := sum_nonneg fun i _ ↦ (m.G_mem i hx.1).1
  have hz : 0 ≤ z := le_max_right ..
  refine m.finish a ht D (fun S ↦ add_nonneg
    (add_nonneg (le_min zero_le_one (hf S)) a.pos.le) (mul_nonneg hz (m.miss_mem z S).1)) ?_ ?_
  · let B : Book n b l := fun _ _ ↦ .inr j
    refine ⟨B,fun S hs _ ↦ ?_⟩
    refine le_trans ?_ (m.floor_run (R := R) (B := B) j (mem_slice.mp hs) rfl)
    have he : m.V S ≤ x + F S := m.excess hx.1 S
    have hxz : x - η ≤ z := le_max_left ..
    rw [show q j = z from hj]
    unfold D
    rcases le_total 1 (F S) with h1|h1
    · rw [min_eq_left h1];linarith only [(m.val_mem S).2,hz,a.pos]
    · rw [min_eq_right h1];linarith only [he,hxz]
  · have hs := slice_ne (α := Fin n) (t := t) (by simpa)
    refine (expect_le_expect (g := fun S ↦ 3*F S + 3*η^2 + 3*(z*m.miss z S)^2) ?_).trans ?_
    · intro S _
      let u := min 1 (F S)
      have hu : 0 ≤ u := le_min zero_le_one (hf S)
      have hh : u^2 ≤ F S := by
        rw [sq]
        exact (mul_le_of_le_one_right hu (min_le_left ..)).trans (min_le_right ..)
      change (u + η + z*m.miss z S)^2 ≤ _
      linarith only [hh,sq_nonneg (u-η),sq_nonneg (η-z*m.miss z S),sq_nonneg (z*m.miss z S-u)]
    · simp only [expect_add_distrib,← mul_expect,expect_const hs]
      have hg' : (𝔼 S ∈ slice (Fin n) t, F S) ≤ 2*η^2 := m.few_gains a ht hx.1 ha hh h
      have hm : (𝔼 S ∈ slice (Fin n) t, (z * m.miss z S)^2) ≤ 12*η^2 :=
        m.few_misses a ht hx.2 h' hg
      linarith only [hg',hm,sq_nonneg η]

end Market

end Phase

end ProphetSeparation.Online

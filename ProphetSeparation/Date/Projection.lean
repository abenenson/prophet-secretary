module

public import ProphetSeparation.Date.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Marginals of finite product laws

A projection can discard labels and apply a separate function to each
retained value. A product weight on the discarded labels factors out.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Date

open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable {m : ℕ} (I : Instance n) (J : Instance m) (f : Fin n ↪ Fin m)

private theorem atom_sum (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ (I i).support) :
    (∑ y ∈ Fintype.piFinset (fun i ↦ (I i).support),
      F y * ∏ i, if x i = y i then (1 : ℝ) else 0) = F x := by
  classical
  rw [sum_eq_single x]
  · simp
  · intro y _ hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm hy)
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), mul_zero]
  · exact fun he ↦ (he (Fintype.mem_piFinset.mpr hx)).elim

theorem joint_weight (r : Fin n → ℝ → ℝ) (q : Fin m → ℝ → ℝ) :
    joint J (fun x ↦ (∏ i, r i (x (f i))) * ∏ j ∈ univ \ univ.map f, q j (x j)) =
      (∏ i, (J (f i)).mean (r i)) * ∏ j ∈ univ \ univ.map f, (J j).mean (q j) := by
  classical
  let p := Function.extend f r q
  have split (H : Fin m → (ℝ → ℝ) → ℝ) :
      (∏ j, H j (p j)) =
      (∏ i, H (f i) (r i)) * ∏ j ∈ univ \ univ.map f, H j (q j) := by
    rw [← prod_sdiff (subset_univ (univ.map f)), mul_comm, prod_map]
    congr 1
    · simp only [p, f.injective.extend_apply]
    refine prod_congr rfl fun j hj ↦ ?_
    have hj' : ¬ ∃ i, f i = j := by simpa using (mem_sdiff.mp hj).2
    rw [show p j = q j from Function.extend_apply' _ _ _ hj']
  have h := joint_prod J p
  rw [split (fun j ↦ (J j).mean)] at h
  convert h using 2
  exact funext fun x ↦ (split fun j u ↦ u (x j)).symm

theorem joint_project (g : Fin n → ℝ → ℝ)
    (hs : ∀ i v, v ∈ (J (f i)).support → g i v ∈ (I i).support)
    (hm : ∀ i h, (J (f i)).mean (fun v ↦ h (g i v)) = (I i).mean h)
    (F : (Fin n → ℝ) → ℝ) (q : Fin m → ℝ → ℝ) :
    joint J (fun x ↦ F (fun i ↦ g i (x (f i))) * ∏ j ∈ univ \ univ.map f, q j (x j)) =
      joint I F * ∏ j ∈ univ \ univ.map f, (J j).mean (q j) := by
  classical
  let D := Fintype.piFinset (fun i ↦ (I i).support)
  let atom (y x : Fin n → ℝ) := ∏ i, if x i = y i then (1 : ℝ) else 0
  let z (x : Fin m → ℝ) (i : Fin n) := g i (x (f i))
  let w (x : Fin m → ℝ) := ∏ j ∈ univ \ univ.map f, q j (x j)
  let W := ∏ j ∈ univ \ univ.map f, (J j).mean (q j)
  calc
    _ = ∑ y ∈ D, F y * joint J (fun x ↦ atom y (z x) * w x) := by
      unfold joint
      simp only [mul_sum]
      rw [sum_comm (s := D)]
      refine sum_congr rfl fun x hx ↦ ?_
      have he : (∑ y ∈ D, F y * atom y (z x)) = F (z x) :=
        atom_sum I F _ fun i ↦ hs i _ (Fintype.mem_piFinset.mp hx (f i))
      change _ * (F (z x) * w x) = _
      rw [← he, sum_mul, mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ y ∈ D, F y * (joint I (atom y) * W) := by
      refine sum_congr rfl fun y _ ↦ congrArg (F y * ·) ?_
      have h := joint_weight J f (fun i v ↦ if g i v = y i then 1 else 0) q
      have e (i : Fin n) := hm i (fun v ↦ if v = y i then 1 else 0)
      have b : joint I (atom y) = _ := joint_prod I (fun i v ↦ if v = y i then 1 else 0)
      rw [b]
      simpa only [e] using h
    _ = _ := by
      unfold joint
      simp only [mul_sum, sum_mul]
      rw [sum_comm (s := D)]
      refine sum_congr rfl fun x hx ↦ ?_
      have he : (∑ y ∈ D, F y * atom y x) = F x := atom_sum I F _ (Fintype.mem_piFinset.mp hx)
      rw [← he, mul_sum, sum_mul]
      exact sum_congr rfl fun _ _ ↦ by unfold W; ring

theorem prophet_sub (hn : 0 < n) (h : ∀ i, J (f i) = I i) : prophet I ≤ prophet J := by
  have he := joint_project I J f (fun _ v ↦ v) (by simp [h]) (by simp [h]) best (fun _ _ ↦ 1)
  simp only [prod_const_one, mul_one, show ∀ j, (J j).mean (fun _ ↦ 1) = 1 by
    simp [Law.mean, Law.total]] at he
  rw [prophet, ← he]
  refine joint_mono J fun x _ ↦ ?_
  let i : Fin n := ⟨0, hn⟩
  rw [best, best, dite_eq_left ⟨i, mem_univ _⟩, dite_eq_left ⟨f i, mem_univ _⟩]
  exact sup'_le _ _ fun j _ ↦ le_sup' _ (mem_univ (f j))

theorem prophet_nn (hn : 0 < n) : 0 ≤ prophet I := by
  refine sum_nonneg fun x hx ↦ ?_
  have h := Fintype.mem_piFinset.mp hx
  refine mul_nonneg (prod_nonneg fun i _ ↦ (I i).mass_nonneg _ (h i)) ?_
  let i : Fin n := ⟨0, hn⟩
  rw [best, dite_eq_left ⟨i, mem_univ _⟩]
  exact ((I i).value_nonneg _ (h i)).trans (le_sup' _ (mem_univ _))

end ProphetSeparation.Date

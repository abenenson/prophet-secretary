module

public import ProphetSeparation.Flags.Model
public import ProphetSeparation.Winner
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
# Price rows for finite independent offers

Each row is a half-open price interval. Strict exceedance at its left
endpoint takes account of all jumps at the same price together.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Flags
open Finset MeasureTheory

variable {n : ℕ}

theorem tail_mem (L : Law) (x : ℝ) : tail L x ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sum_nonneg fun v hv ↦ mul_nonneg (L.mass_nonneg _ hv) (by dsimp only; split <;> simp), ?_⟩
  exact (sum_le_sum fun v hv ↦ mul_le_of_le_one_right (L.mass_nonneg v hv)
    (show (if x < v then (1:ℝ) else 0) ≤ 1 by split <;> simp)).trans_eq L.total

theorem tail_anti (L : Law) : Antitone (tail L) := by
  intro a b hab
  exact sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left
    (by dsimp only; split_ifs <;> first | exact le_rfl | exact zero_le_one | linarith) (L.mass_nonneg v hv)

/-- Descending price thresholds with a final zero. -/
structure Prices where
  N : ℕ
  x : ℕ → ℝ
  last : x N = 0
  step : ∀ j < N, x (j+1) ≤ x j

namespace Prices

variable (a : Prices)

def Covers (v : ℝ) : Prop := ∃ j ≤ a.N, a.x j = v

theorem exists_cover (I : Instance n) :
    ∃ a : Prices, ∀ i, ∀ v ∈ (I i).support, a.Covers v := by
  let S := univ.biUnion fun i ↦ (I i).support
  let e := S.orderEmbOfFin rfl
  let x (j : ℕ) := if h : j < S.card then e (Fin.rev ⟨j,h⟩) else 0
  have step (j : ℕ) (hj : j < S.card) : x (j+1) ≤ x j := by
    simp only [x, dite_eq_left hj]
    split
    · exact e.monotone (Fin.rev_le_rev.mpr (by simp [Fin.le_def]))
    · have hm : e (Fin.rev ⟨j,hj⟩) ∈ S := S.orderEmbOfFin_mem _ _
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hm
      exact (I i).value_nonneg _ hi
  refine ⟨⟨S.card,x,by simp [x],step⟩, ?_⟩
  intro i v hv
  have hm : v ∈ Set.range e := by
    change v ∈ Set.range (S.orderEmbOfFin rfl)
    rw [range_orderEmbOfFin]
    exact mem_biUnion.mpr ⟨i,mem_univ _,hv⟩
  obtain ⟨l,rfl⟩ := hm
  refine ⟨l.rev.val, l.rev.isLt.le, ?_⟩
  change x l.rev.val = _
  unfold x
  rw [dite_eq_left l.rev.isLt]
  exact congrArg e (Fin.rev_rev _)

theorem mono {i j : ℕ} (hi : i ≤ j) (hj : j ≤ a.N) : a.x j ≤ a.x i := by
  induction j, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (a.step j hj).trans (ih (by omega))

theorem top {v : ℝ} (h : a.Covers v) : v ≤ a.x 0 := by
  obtain ⟨j,hj,rfl⟩ := h
  exact a.mono (Nat.zero_le _) hj

theorem test {v y : ℝ} (h : a.Covers v) {j : ℕ} (hj : j < a.N)
    (hy : y ∈ Set.Ico (a.x (j+1)) (a.x j)) : y < v ↔ a.x (j+1) < v := by
  obtain ⟨l,hl,rfl⟩ := h
  exact ⟨hy.1.trans_lt, fun hv ↦ hy.2.trans_le (a.mono
    (by by_contra! hc; exact hv.not_ge (a.mono hc hl)) hj.le)⟩

def width (j : ℕ) := a.x (j-1) - a.x j

theorem width_nn {j : ℕ} (hj : j ≤ a.N) : 0 ≤ a.width j :=
  sub_nonneg.mpr (a.mono (Nat.sub_le ..) hj)

/-- Sum a step function that vanishes from the top threshold onwards. -/
theorem integral (f : ℝ → ℝ) (ht : ∀ y ≥ a.x 0, f y = 0)
    (hs : ∀ j < a.N, ∀ y ∈ Set.Ico (a.x (j+1)) (a.x j), f y = f (a.x (j+1))) :
    (∫ y in Set.Ici (0 : ℝ), f y) = ∑ j ∈ range (a.N+1), a.width j * f (a.x j) := by
  suffices ∀ m ≤ a.N, IntegrableOn f (Set.Ici (a.x m)) ∧
      (∫ y in Set.Ici (a.x m), f y) = ∑ j ∈ range (m+1), a.width j * f (a.x j) by
    simpa only [a.last] using (this _ le_rfl).2
  intro m hm
  induction m with
  | zero =>
    have he : Set.EqOn f (fun _ ↦ 0) (Set.Ici (a.x 0)) := fun y hy ↦ ht y hy
    rw [integrableOn_congr_fun he measurableSet_Ici, setIntegral_congr_fun measurableSet_Ici he]
    simp [width]
  | succ j ih =>
    obtain ⟨hi,he⟩ := ih (by omega)
    have hc : Set.EqOn f (fun _ ↦ f (a.x (j+1))) (Set.Ico (a.x (j+1)) (a.x j)) :=
      fun y hy ↦ hs j hm y hy
    have hI : IntegrableOn f (Set.Ico (a.x (j+1)) (a.x j)) := by
      rw [integrableOn_congr_fun hc measurableSet_Ico]
      exact integrableOn_const (by simp [Real.volume_Ico])
    rw [← Set.Ico_union_Ici_eq_Ici (a.step j hm), integrableOn_union,
      setIntegral_union (by grind) measurableSet_Ici hI hi, he, sum_range_succ _ (j+1),
      setIntegral_congr_fun measurableSet_Ico hc, setIntegral_const, Real.volume_real_Ico_of_le
        (a.step j hm), smul_eq_mul, add_comm (_ * _)]
    exact ⟨⟨hI,hi⟩, rfl⟩

theorem no_tail (L : Law) (h : ∀ v ∈ L.support, a.Covers v)
    {y : ℝ} (hy : a.x 0 ≤ y) : tail L y = 0 :=
  sum_eq_zero fun v hv ↦ by simp [(le_trans (a.top (h v hv)) hy).not_gt]

theorem same_tail (L : Law) (h : ∀ v ∈ L.support, a.Covers v)
    {j : ℕ} (hj : j < a.N) {y : ℝ} (hy : y ∈ Set.Ico (a.x (j+1)) (a.x j)) :
    tail L y = tail L (a.x (j+1)) :=
  sum_congr rfl fun v hv ↦ by simp [a.test (h v hv) hj hy]

end Prices

def hit (I : Instance n) (x : ℝ) : ℝ := 1 - ∏ i, (1 - tail (I i) x)

def pooledHit (I : Instance n) (K : Finset (Fin n)) (x : ℝ) : ℝ :=
  1 - (∏ i ∈ K, (1 - tail (I i) x)) * Real.exp (-(∑ i ∈ univ \ K, tail (I i) x))

variable (I : Instance n)

private theorem hit_eq {y : ℝ} (hy : 0 ≤ y) :
    hit I y = joint I (fun z ↦ if y < best z then 1 else 0) := by
  let f (_ : Fin n) (v : ℝ) : ℝ := if y < v then 0 else 1
  have he (i : Fin n) : 1 - tail (I i) y = (I i).mean (f i) := by
    rw [← (I i).total, tail, Law.mean, Law.mean, ← sum_sub_distrib]
    exact sum_congr rfl fun v _ ↦ by dsimp [f]; split <;> simp
  rw [hit, prod_congr rfl (fun i _ ↦ he i), ← joint_prod]
  nth_rw 1 [← joint_one I]
  rw [joint, joint,
    joint, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ ↦ ?_
  by_cases h : y < best z
  · have hx : ∃ i, y < z i := by
      by_contra! hle
      apply h.not_ge
      unfold best
      split
      · exact sup'_le _ _ fun i _ ↦ hle i
      · exact hy
    obtain ⟨i,hi⟩ := hx
    rw [prod_eq_zero (f := fun j ↦ f j (z j)) (mem_univ i) (by simp [f,hi])]
    simp [h]
  · have hle (i : Fin n) : ¬ y < z i := fun hi ↦ h (hi.trans_le (General.le_best z i))
    simp [h,f,hle]

theorem prophet_integral : prophet I = ∫ y in Set.Ici (0:ℝ), hit I y := by
  let g (z : Fin n → ℝ) (y : ℝ) :=
    (∏ i, (I i).mass (z i)) * (if y < best z then (1:ℝ) else 0)
  have he (z : Fin n → ℝ) : Set.EqOn (g z)
      ((Set.Ico 0 (best z)).indicator (fun _ ↦ ∏ i, (I i).mass (z i))) (Set.Ici 0) := by
    intro y hy
    simp [g, Set.indicator, show 0 ≤ y from hy]
  have hi (z : Fin n → ℝ) : IntegrableOn (g z) (Set.Ici 0) := by
    rw [integrableOn_congr_fun (he z) measurableSet_Ici, integrableOn_indicator_iff measurableSet_Ico.nullMeasurableSet]
    rw [Set.inter_eq_left.mpr Set.Ico_subset_Ici_self]
    exact integrableOn_const (by simp [Real.volume_Ico])
  rw [setIntegral_congr_fun measurableSet_Ici
    (show Set.EqOn (hit I) (fun y ↦ ∑ z ∈ Fintype.piFinset fun i ↦ (I i).support, g z y)
      (Set.Ici 0) from fun _ hy ↦ hit_eq I hy), integral_finsetSum _ (fun z _ ↦ hi z)]
  refine sum_congr rfl fun z hz ↦ ?_
  have hn := General.best_nonneg (fun i ↦ (I i).value_nonneg (z i) (Fintype.mem_piFinset.mp hz i))
  rw [setIntegral_congr_fun measurableSet_Ici (he z), setIntegral_indicator measurableSet_Ico,
    Set.inter_eq_right.mpr Set.Ico_subset_Ici_self, setIntegral_const,
    Real.volume_real_Ico_of_le hn, sub_zero, smul_eq_mul, mul_comm]

namespace Prices

variable (a : Prices) (h : ∀ i, ∀ v ∈ (I i).support, a.Covers v)
include h

theorem prophet_sum : prophet I = ∑ j ∈ range (a.N+1), a.width j * hit I (a.x j) := by
  rw [prophet_integral]
  apply a.integral
  · intro y hy
    simp [hit, fun i ↦ a.no_tail _ (h i) hy]
  · intro j hj y hy
    simp only [hit, fun i ↦ a.same_tail _ (h i) hj hy]

theorem proxy_sum (K : Finset (Fin n)) :
    proxy I K = ∑ j ∈ range (a.N+1), a.width j * pooledHit I K (a.x j) := by
  apply a.integral (pooledHit I K)
  · intro y hy
    simp [pooledHit, fun i ↦ a.no_tail _ (h i) hy]
  · intro j hj y hy
    simp only [pooledHit, fun i ↦ a.same_tail _ (h i) hj hy]

end Prices
end ProphetSeparation.Flags

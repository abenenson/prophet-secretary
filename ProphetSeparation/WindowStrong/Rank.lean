module

public import ProphetSeparation.WindowStrong.Clock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Localization in the offline ranking

With lexicographic tie breaking, a positive-mass type wins precisely
when all other keys lie below it. We use this conditional product
at the two boundary keys, including when there are ties in the offers.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WindowStrong

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n)


open Date
open Window (Ranked Key key keys key_mem amount)

variable (w : Selector n) (i : Fin n) (x : ℝ)

/-- Test whether every label other than `i` lies below the specified key. -/
def below (y : Fin n → ℝ) :=
  ∏ j ∈ univ.erase i, if key j (y j) ≤ key i x then (1:ℝ) else 0

/-- The indicator of a high conditional winning probability. -/
def high : ℝ := if 0.97 < choiceProb I w i x then 1 else 0

/-- The low-score tail, ignoring zero-mass types. -/
def low (γ : ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  if choiceProb I w i x < γ ∧ 0 < (I i).mass x then 1 else 0

/-- Winner mass of the indicated event off the specified label. -/
def off (j : Fin n) (f : Fin n → ℝ → ℝ) :=
  ∑ i ∈ univ.erase j, (I i).mean (fun x ↦ choiceProb I w i x * f i x)

/-- High-score winner mass outside one label. -/
def rivals (j : Fin n) := off I w j (high I w)

theorem below_iff (y : Fin n → ℝ) :
    below i x y = if ∀ j ≠ i, key j (y j) ≤ key i x then 1 else 0 := by
  unfold below
  split
  · rename_i h
    exact prod_eq_one fun j hj ↦ ite_eq_left (h j (mem_erase.mp hj).1)
  rename_i h
  push Not at h
  obtain ⟨j, hj, he⟩ := h
  exact prod_eq_zero (mem_erase.mpr ⟨hj, mem_univ _⟩) (ite_eq_right (not_le.mpr he))

theorem key_label {i j : Fin n} {u v : ℝ} (h : key i u = key j v) : i = j :=
  congrArg (fun z : Key n ↦ (ofLex z).2) h

theorem below_mass (hw : Ranked w) (hx : x ∈ (I i).support) :
    joint I (fun y ↦ if y i = x ∧ w y = i then 1 else 0) = (I i).mass x * joint I (below i x) := by
  let f := fun (j : Fin n) (v : ℝ) ↦ if j = i then (if v = x then (1:ℝ) else 0)
    else if key j v ≤ key i x then 1 else 0
  have hf (y : Fin n → ℝ) : (if y i = x ∧ w y = i then (1:ℝ) else 0) =
      ∏ j, f j (y j) := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    have he : (∏ j ∈ univ.erase i, f j (y j)) = below i x y :=
      prod_congr rfl fun j hj ↦ ite_eq_right (mem_erase.mp hj).1
    rw [he, below_iff, show f i (y i) = _ from ite_eq_left (rfl : i = i)]
    by_cases hv : y i = x
    · have he' : w y = i ↔ ∀ j ≠ i, key j (y j) ≤ key i x := by
        constructor
        · intro h j _
          simpa [h, hv] using hw y j
        intro h
        by_contra hne
        exact hne (key_label (le_antisymm (h _ hne) (by simpa [hv] using hw y i)))
      simp [hv, he']
    simp [hv]
  have he : (I i).mean (f i) = (I i).mass x := by simp [Law.mean, f, mul_ite, hx]
  simp_rw [hf]
  unfold below
  rw [joint_prod, ← mul_prod_erase _ _ (mem_univ i), he,
    joint_prod_on I (univ.erase i) (fun j v ↦ if key j v ≤ key i x then 1 else 0)]
  refine congrArg (_ * ·) (prod_congr rfl fun j hj ↦ ?_)
  simp [f, (mem_erase.mp hj).1]

theorem ranked_score (hw : Ranked w) (hx : x ∈ (I i).support) (hp : 0 < (I i).mass x) :
    choiceProb I w i x = joint I (below i x) := by
  rw [choiceProb, ite_eq_left hx, below_mass I w i x hw hx, mul_div_cancel_left₀ _ hp.ne']

theorem high_mass (hw : Ranked w) (hx : x ∈ (I i).support) (hh : 0.97 < choiceProb I w i x) :
    0 < (I i).mass x := by
  by_contra! h
  have he := le_antisymm h ((I i).mass_nonneg x hx)
  rw [choiceProb, ite_eq_left hx, below_mass I w i x hw hx, he, div_zero] at hh
  norm_num at hh

variable {I w}

theorem high_mem : high I w i x ∈ Icc (0:ℝ) 1 := by
  unfold high
  split <;> simp

theorem rivals_nn (I : Instance n) (w : Selector n) (j : Fin n) :
    0 ≤ rivals I w j := by
  unfold rivals off
  refine sum_nonneg fun i _ ↦ mean_nn (I i) fun v _ ↦ mul_nonneg (choiceProb_mem I w i v).1
    (high_mem (I := I) (w := w) i v).1

/-- The winning probability in the low-score tail is bounded by its cutoff. -/
theorem low_tail (hw : Ranked w) {γ : ℝ} (hg : 0 ≤ γ) :
    amount I (fun i v ↦ choiceProb I w i v * low I w γ i v) ≤ γ := by
  let P := fun z : Key n ↦ choiceProb I w (ofLex z).2 (ofLex z).1 < γ ∧
    0 < (I (ofLex z).2).mass (ofLex z).1
  let L := (keys I).filter P
  unfold amount
  rw [choice_transfer]
  by_cases hl : L.Nonempty
  · let z := L.max' hl
    obtain ⟨hz, h⟩ := mem_filter.mp (show z ∈ L from max'_mem L hl)
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hz
    obtain ⟨v, hv, hv'⟩ := mem_image.mp hi
    rw [← hv'] at h
    change choiceProb I w i v < γ ∧ 0 < (I i).mass v at h
    refine le_trans ?_ h.1.le
    rw [ranked_score I w i v hw hv h.2]
    refine joint_mono I fun y hy ↦ ?_
    rw [ite_eq_left (mem_univ _), low, below_iff]
    split
    · rename_i hp
      have hm := le_max' L (key (w y) (y (w y)))
        (mem_filter.mpr ⟨key_mem I _ (hy _), hp⟩)
      rw [show L.max' hl = key i v from hv'.symm] at hm
      rw [ite_eq_left (fun j _ ↦ (hw y j).trans hm)]
    split <;> norm_num
  have he : joint I (fun _ ↦ 0) = 0 := by simp [joint]
  refine le_trans ?_ (he.le.trans hg)
  refine joint_mono I fun y hy ↦ ?_
  rw [ite_eq_left (mem_univ _), low]
  split
  · rename_i hp
    exact (hl ⟨key (w y) (y (w y)), mem_filter.mpr ⟨key_mem I _ (hy _), hp⟩⟩).elim
  exact le_rfl

/-- All but at most three percent of high-score winning mass lies on
one label. If any such types occur, take the least high-score key. -/
theorem high_tail (hw : Ranked w) (hn : 0 < n) : ∃ j, rivals I w j ≤ 0.03 := by
  let P := fun z : Key n ↦ 0.97 < choiceProb I w (ofLex z).2 (ofLex z).1
  let L := (keys I).filter P
  by_cases hl : L.Nonempty
  · let z := L.min' hl
    obtain ⟨hz, h⟩ := mem_filter.mp (show z ∈ L from min'_mem L hl)
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hz
    obtain ⟨v, hv, hv'⟩ := mem_image.mp hi
    rw [← hv'] at h
    change 0.97 < choiceProb I w i v at h
    have hp := high_mass I w i v hw hv h
    rw [ranked_score I w i v hw hv hp] at h
    refine ⟨i, le_trans (b := 1 - joint I (below i v)) ?_ (by linarith only [h])⟩
    have he : 1 - joint I (below i v) = joint I (fun y ↦ 1 - below i v y) := by
      conv_lhs => rw [← joint_one I]
      unfold joint
      simp only [mul_sub, sum_sub_distrib]
    rw [rivals, off, choice_transfer, he]
    refine joint_mono I fun y hy ↦ ?_
    rw [below_iff, high]
    split_ifs with hi' hh hb
    · have hm := min'_le L (key (w y) (y (w y))) (mem_filter.mpr ⟨key_mem I _ (hy _), hh⟩)
      rw [show L.min' hl = key i v from hv'.symm] at hm
      have hne := (mem_erase.mp hi').1
      exact (hne (key_label (le_antisymm (hb _ hne) hm))).elim
    all_goals norm_num
  let i : Fin n := ⟨0, hn⟩
  refine ⟨i, ?_⟩
  have he : joint I (fun _ ↦ 0) = 0 := by simp [joint]
  rw [rivals, off, choice_transfer]
  refine le_trans ?_ (he.le.trans (by norm_num : (0:ℝ) ≤ 0.03))
  refine joint_mono I fun y hy ↦ ?_
  have hx : ¬0.97 < choiceProb I w (w y) (y (w y)) :=
    fun h ↦ hl ⟨key (w y) (y (w y)), mem_filter.mpr ⟨key_mem I _ (hy _), h⟩⟩
  simp [high, hx]

end ProphetSeparation.WindowStrong

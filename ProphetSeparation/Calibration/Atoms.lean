module

public import ProphetSeparation.Calibration.Priority
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive-mass atoms and priority intervals

Discard null atoms only when forming the sums. An atom occupies
the interval between the probabilities of missing all preceding
offers and of missing those offers together with the atom itself.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration


open Set

open Finset

variable {n : ℕ} {I : Instance n} {i : Fin n} {v : ℝ}

/-- Non-null support of a finite law. -/
def atoms (L : Law) := L.support.filter fun v ↦ 0 < L.mass v

/-- Total label mass strictly ahead of the offer v. -/
def ahead (L : Law) (v : ℝ) := ∑ u ∈ (atoms L).filter (v < ·), L.mass u

/-- The probability of missing all offers weakly ahead of the specified pair. -/
def below (I : Instance n) (i : Fin n) (v : ℝ) (j : Fin n) :=
  (I j).mean (fun u ↦ if key j u < key i v then 1 else 0)

/-- Larger rank endpoint at the start of the atom. -/
def enter (I : Instance n) (i : Fin n) (v : ℝ) := ∏ j, miss I i v j

/-- Smaller rank endpoint at the end of the atom. -/
def leave (I : Instance n) (i : Fin n) (v : ℝ) := ∏ j, below I i v j

theorem atom_mem {L : Law} {x : ℝ} (h : x ∈ atoms L) : x ∈ L.support :=
  (mem_filter.mp h).1

theorem atom_pos {L : Law} {x : ℝ} (h : x ∈ atoms L) : 0 < L.mass x :=
  (mem_filter.mp h).2

theorem atom_mean (L : Law) (f : ℝ → ℝ) :
    L.mean f = ∑ x ∈ atoms L, L.mass x * f x := by
  symm
  apply sum_subset (filter_subset _ _)
  intro x hx h
  have he : L.mass x = 0 := (L.mass_nonneg x hx).eq_or_lt.resolve_right
    (fun ht ↦ h (mem_filter.mpr ⟨hx, ht⟩)) |>.symm
  simp [he]

theorem atom_total (L : Law) : ∑ x ∈ atoms L, L.mass x = 1 := by
  simpa [Law.mean, L.total] using (atom_mean L (fun _ ↦ 1)).symm

theorem ahead_nonneg (L : Law) (x : ℝ) : 0 ≤ ahead L x :=
  sum_nonneg fun _ h ↦ (atom_pos (mem_filter.mp h).1).le

theorem ahead_add {L : Law} {x : ℝ} (h : x ∈ atoms L) :
    ahead L x + L.mass x = ∑ u ∈ (atoms L).filter (x ≤ ·), L.mass u := by
  have he : (atoms L).filter (x ≤ ·) = insert x ((atoms L).filter (x < ·)) := by
    ext u
    simp only [mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hu, hx⟩
      rcases hx.eq_or_lt with rfl | he
      · exact Or.inl rfl
      · exact Or.inr ⟨hu, he⟩
    · rintro (rfl | ⟨hu, he⟩)
      · exact ⟨h, le_rfl⟩
      · exact ⟨hu, he.le⟩
  rw [he, sum_insert (by simp), add_comm]
  rfl

theorem ahead_add_le {L : Law} {x : ℝ} (h : x ∈ atoms L) : ahead L x + L.mass x ≤ 1 := by
  rw [ahead_add h, ← atom_total L]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ hu _ ↦ (atom_pos hu).le

theorem miss_self (I : Instance n) (i : Fin n) (v : ℝ) : miss I i v i = 1 - ahead (I i) v := by
  rw [miss, atom_mean, eq_sub_iff_add_eq, ahead, sum_filter, ← sum_add_distrib]
  refine Eq.trans ?_ (atom_total (I i))
  apply sum_congr rfl
  intro u _
  have he : key i u ≤ key i v ↔ u ≤ v := by
    simp [key, Prod.Lex.toLex_lt_toLex, le_iff_lt_or_eq]
  rcases le_or_gt u v with h | h
  · simp [he, h, h.not_gt]
  · simp [he, h, h.not_ge]

theorem below_self (hv : v ∈ atoms (I i)) :
    below I i v i = 1 - (ahead (I i) v + (I i).mass v) := by
  rw [below, atom_mean, eq_sub_iff_add_eq, ahead_add hv, sum_filter, ← sum_add_distrib]
  refine Eq.trans ?_ (atom_total (I i))
  apply sum_congr rfl
  intro u _
  have he : key i u < key i v ↔ u < v := by simp [key, Prod.Lex.toLex_lt_toLex]
  rcases lt_or_ge u v with h | h
  · simp [he, h, h.not_ge]
  · simp [he, h, h.not_gt]

theorem below_other {j : Fin n} (h : j ≠ i) : below I i v j = miss I i v j := by
  unfold below miss
  congr 1
  ext u
  have hn : key j u ≠ key i v := fun he ↦ h (congrArg (fun k : ℝ ×ₗ Fin n ↦ (ofLex k).2) he)
  simp only [lt_iff_le_and_ne, and_iff_left hn]

theorem enter_eq (hn : 0 < n) (hv : v ∈ atoms (I i)) :
    enter I i v = (1 - ahead (I i) v) * choiceProb I (priority hn) i v := by
  rw [enter, ← mul_prod_erase _ _ (mem_univ i), miss_self,
    priority_score I hn i (atom_mem hv) (atom_pos hv)]

theorem leave_eq (hn : 0 < n) (hv : v ∈ atoms (I i)) :
    leave I i v = (1 - (ahead (I i) v + (I i).mass v)) * choiceProb I (priority hn) i v := by
  rw [leave, ← mul_prod_erase _ _ (mem_univ i), below_self hv,
    priority_score I hn i (atom_mem hv) (atom_pos hv)]
  exact congrArg (_ * ·) (prod_congr rfl fun _ hj ↦ below_other (mem_erase.mp hj).1)

private theorem indicator_mono (L : Law) (f g : ℝ → Prop) [DecidablePred f] [DecidablePred g]
    (h : ∀ u, f u → g u) :
    L.mean (fun u ↦ if f u then 1 else 0) ≤ L.mean (fun u ↦ if g u then 1 else 0) := by
  refine sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left ?_ (L.mass_nonneg u hu)
  by_cases hf : f u
  · simp [hf, h u hf]
  simp [hf]
  split <;> norm_num

theorem miss_nonneg (I : Instance n) (i : Fin n) (v : ℝ) (j : Fin n) : 0 ≤ miss I i v j :=
  sum_nonneg fun u hu ↦ mul_nonneg ((I j).mass_nonneg u hu) (by dsimp; split <;> norm_num)

theorem priority_mono (hn : 0 < n) {u : ℝ} (hu : u ∈ atoms (I i)) (hv : v ∈ atoms (I i))
    (h : u ≤ v) : choiceProb I (priority hn) i u ≤ choiceProb I (priority hn) i v := by
  rw [priority_score I hn i (atom_mem hu) (atom_pos hu),
    priority_score I hn i (atom_mem hv) (atom_pos hv)]
  have hk : key i u ≤ key i v :=
    Prod.Lex.toLex_le_toLex.mpr (h.eq_or_lt.elim (fun h' ↦ Or.inr ⟨h', le_rfl⟩) Or.inl)
  refine prod_le_prod₀ (fun _ _ ↦ miss_nonneg _ _ _ _) fun j _ ↦ ?_
  exact indicator_mono _ (fun x ↦ key j x ≤ key i u) (fun x ↦ key j x ≤ key i v)
    fun _ h' ↦ h'.trans hk

theorem rank_order {j : Fin n} {u : ℝ} (h : key i v < key j u) :
    enter I i v ≤ leave I j u := by
  refine prod_le_prod₀ (fun _ _ ↦ miss_nonneg _ _ _ _) fun m _ ↦ ?_
  exact indicator_mono _ (fun x ↦ key m x ≤ key i v) (fun x ↦ key m x < key j u)
    fun _ h' ↦ h'.trans_lt h

theorem rank_bounds (hn : 0 < n) (hv : v ∈ atoms (I i)) :
    0 ≤ leave I i v ∧ leave I i v ≤ enter I i v ∧ enter I i v ≤ 1 := by
  have h := choiceProb_mem I (priority hn) i v
  rw [leave_eq hn hv, enter_eq hn hv]
  refine ⟨mul_nonneg (sub_nonneg.mpr (ahead_add_le hv)) h.1,
    mul_le_mul_of_nonneg_right (sub_le_sub_left (le_add_of_nonneg_right (atom_pos hv).le) _) h.1,
    ?_⟩
  exact (mul_le_of_le_one_left h.1 (sub_le_self _ (ahead_nonneg _ _))).trans h.2

end ProphetSeparation.Calibration

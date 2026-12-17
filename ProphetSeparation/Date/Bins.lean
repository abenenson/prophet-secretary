module

public import ProphetSeparation.Date.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independent bins and distinct positions

For an arbitrary positional table, count only selections that would be
safe independently of the order inside their date bin. `bin_step` keeps
the contributions for no label, or one label, assigned to the initial
bin. This avoids a separate estimate for each possible collision.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Date

open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

open Barrier

/-- Adding a possible slot for each label includes all assignments in
which at most one of the labels uses that slot. -/
theorem prod_linear (S : Finset (Fin n)) (g h : Fin n → ℝ)
    (hg : ∀ i, 0 ≤ g i) (hh : ∀ i, 0 ≤ h i) :
    (∏ i ∈ S, g i) + ∑ i ∈ S, h i * ∏ j ∈ S.erase i, g j ≤
      ∏ i ∈ S, (g i + h i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi, erase_insert hi]
    have e : (∑ j ∈ S, h j * ∏ k ∈ (insert i S).erase j, g k) =
        g i * ∑ j ∈ S, h j * ∏ k ∈ S.erase j, g k := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := ne_of_mem_of_not_mem hj hi |>.symm
      rw [erase_insert_of_ne hij, prod_insert (notMem_mono (erase_subset j S) hi)]
      ring
    rw [e, add_mul]
    have hprod := prod_le_prod₀ (s := S) (f := g) (g := fun k ↦ g k + h k)
      (fun k _ ↦ hg k) (fun k _ ↦ le_add_of_nonneg_right (hh k))
    linarith only [mul_le_mul_of_nonneg_left ih (hg i),
      mul_le_mul_of_nonneg_left hprod (hh i)]

private theorem exchange (S : Finset (Fin n)) (F : Fin n → Fin n → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, F i j = ∑ j ∈ S, ∑ i ∈ S.erase j, F i j := by
  have he (G : Fin n → Fin n → ℝ) :
      ∑ i ∈ S, ∑ j ∈ S.erase i, G i j =
        (∑ i ∈ S, ∑ j ∈ S, G i j) - ∑ i ∈ S, G i i := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ hi ↦ sum_erase_eq_sub hi
  rw [he F, he (fun j i ↦ F i j), sum_comm]

/-- Unnormalized payment in a specified slot for independent assignments. -/
def term (S : Finset (Fin n)) (f g : Fin n → ℝ) : ℝ :=
  ∑ i ∈ S, f i * ∏ j ∈ S.erase i, g j

theorem term_add (S : Finset (Fin n)) (f g h : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hh : ∀ i, 0 ≤ h i) :
    term S f g + ∑ i ∈ S, h i * term (S.erase i) f g ≤ term S f (fun j ↦ g j + h j) := by
  simp only [term, mul_sum]
  rw [exchange, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (prod_linear (S.erase i) g h hg hh) (hf i))
  rw [mul_add, mul_sum]
  congr 1
  exact sum_congr rfl fun j _ ↦ by rw [erase_right_comm, mul_left_comm]

variable (I : Instance n) (e : FirstEligible n)

/-- One-slot payment, with no continuation. -/
def cash (l : ℕ) (i : Fin n) := act (I i) (e l i) 0

/-- Probability of declining the offer conditional on its slot. -/
def decline (l : ℕ) (i : Fin n) := Barrier.pass (I i) (e l i)

/-- Total mass of the slots compatible with no trigger through slot `r`,
in a block of length `m` starting at `l`. -/
def free (m l r : ℕ) (i : Fin n) : ℝ :=
  (m : ℝ) - (r + 1 : ℕ) + ∑ k ∈ range (r+1), decline I e (l + k) i

/-- Count payments only when all competitors pass through the *end* of
the selected bin. This is a lower bound even with ties in the bins. -/
def binSum (S : Finset (Fin n)) (m l : ℕ) : ℝ :=
  ∑ r ∈ range m, term S (cash I e (l + r)) (free I e m l r)

theorem cash_nn (l : ℕ) (i : Fin n) : 0 ≤ cash I e l i := by
  exact (act_bounds _ _).1

theorem decline_mem (l : ℕ) (i : Fin n) : decline I e l i ∈ Icc (0 : ℝ) 1 := by
  exact Barrier.pass_mem _ _

theorem free_nn {m r : ℕ} (hr : r < m) (l : ℕ) (i : Fin n) : 0 ≤ free I e m l r i := by
  exact add_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hr))
    (sum_nonneg fun k _ ↦ (decline_mem I e _ i).1)

theorem free_succ (m l r : ℕ) (i : Fin n) :
    free I e (m + 1) l (r + 1) i = free I e m (l + 1) r i + decline I e l i := by
  unfold free
  rw [sum_range_succ' _ (r+1)]
  have he : (fun k ↦ decline I e (l + (k + 1)) i) =
      (fun k ↦ decline I e (l + 1 + k) i) := by
    funext k
    rw [show l + (k + 1) = l + 1 + k by omega]
  rw [he, Nat.add_zero l]
  push_cast
  ring

theorem bin_step (S : Finset (Fin n)) (m l : ℕ) :
    (m : ℝ)^(S.card - 1) * (∑ i ∈ S, cash I e l i) +
      (binSum I e S m (l+1) + ∑ i ∈ S, decline I e l i * binSum I e (S.erase i) m (l+1))
      ≤ binSum I e S (m+1) l := by
  unfold binSum
  rw [sum_range_succ' _ m, add_comm _ (term S _ _)]
  refine add_le_add ?_ ?_
  · rw [Nat.add_zero, term, mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    rw [mul_comm, ← card_erase_of_mem hi, ← prod_const]
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) ?_)
      (cash_nn _ _ _ _)
    intro j _
    simp [free, (decline_mem I e l j).1]
  · simp only [mul_sum]
    rw [sum_comm (s := S), ← sum_add_distrib]
    refine sum_le_sum fun r hr ↦ ?_
    rw [funext (free_succ I e m l r), show l + (r + 1) = l + 1 + r by omega]
    exact term_add S _ _ _ (cash_nn _ _ _) (free_nn I e (mem_range.mp hr) _)
      (fun i ↦ (decline_mem I e l i).1)

/-- A table on padded labels induces independent-bin payments on the
original labels. The falling factorial counts the possible injections
of the original labels into the available positions. -/
theorem run_bound (m : ℕ) (l : ℕ) (U S : Finset (Fin n)) (hu : U.card = m)
    (hs : S ⊆ U) (hz : ∀ i ∈ U, i ∉ S → (I i).mean id = 0) :
    m.descFactorial S.card * run I e m U l ≤ binSum I e S m l := by
  induction m generalizing l U S with
  | zero => simp [run, binSum]
  | succ m ih =>
    let R (i : Fin n) := run I e m (U.erase i) (l+1)
    let B (i : Fin n) := act (I i) (e l i) (R i)
    let d := ((m+1).descFactorial S.card : ℝ)
    let M : ℝ := m + 1
    have hM : 0 < M := by unfold M; positivity
    have hd : 0 ≤ d := Nat.cast_nonneg _
    have hU (i : Fin n) (hi : i ∈ U) : (U.erase i).card = m := by
      rw [card_erase_of_mem hi, hu, Nat.succ_sub_one]
    have dummy : d * (∑ i ∈ U \ S, B i) ≤ M * binSum I e S m (l+1) := by
      have he : ∀ i ∈ U \ S, B i ≤ R i := by
        intro i hi
        have h := (act_bounds (I i) (e l i)).2
        rw [hz i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2] at h
        rw [show B i = _ from act_affine _ _ (R i)]
        exact (add_le_of_nonpos_left h).trans
          (mul_le_of_le_one_left (run_nonneg _ _ _ _ _) (Barrier.pass_mem _ _).2)
      have hm : d * ((U \ S).card : ℝ) = M * (m.descFactorial S.card : ℝ) := by
        rw [card_sdiff_of_subset hs, hu, mul_comm]
        unfold d M
        exact_mod_cast Nat.succ_descFactorial m S.card
      rcases (U \ S).eq_empty_or_nonempty with h | h
      · rw [h, sum_empty, mul_zero]
        exact mul_nonneg hM.le (sum_nonneg fun r hr ↦ sum_nonneg fun i _ ↦
          mul_nonneg (cash_nn _ _ _ _) (prod_nonneg fun j _ ↦
            free_nn I e (mem_range.mp hr) _ _))
      obtain ⟨j, hj, hmax⟩ := exists_max_image (U \ S) R h
      have hj' := mem_sdiff.mp hj
      have hb := ih (l+1) (U.erase j) S (hU _ hj'.1)
        (fun i hi ↦ mem_erase.mpr ⟨fun hij ↦ hj'.2 (hij ▸ hi), hs hi⟩)
        (fun i hi ↦ hz i (mem_of_mem_erase hi))
      refine le_trans (mul_le_mul_of_nonneg_left
        (sum_le_sum (fun i hi ↦ (he i hi).trans (hmax i hi))) hd) ?_
      rw [sum_const, nsmul_eq_mul, ← mul_assoc, hm, mul_assoc]
      exact mul_le_mul_of_nonneg_left hb hM.le
    have active : d * (∑ i ∈ S, B i) ≤ M * ((m : ℝ)^(S.card - 1) *
        (∑ i ∈ S, cash I e l i) + ∑ i ∈ S, decline I e l i * binSum I e (S.erase i) m (l+1)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
      refine sum_le_sum fun i hi ↦ ?_
      have he : d = M * (m.descFactorial (S.card - 1) : ℝ) := by
        have hc : S.card = S.card - 1 + 1 := (Nat.sub_add_cancel (card_pos.mpr ⟨i, hi⟩)).symm
        unfold d M
        conv_lhs => rw [hc, Nat.succ_descFactorial_succ]
        push_cast
        rfl
      have hb := ih (l+1) (U.erase i) (S.erase i) (hU _ (hs hi)) (erase_subset_erase _ hs)
        (fun j hj h ↦ hz j (mem_of_mem_erase hj)
          (fun h' ↦ h (mem_erase.mpr ⟨(mem_erase.mp hj).1, h'⟩)))
      rw [card_erase_of_mem hi] at hb
      rw [he, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hM.le
      have hB : B i = cash I e l i + decline I e l i * R i := act_affine _ _ _
      rw [hB, mul_add, mul_left_comm _ (decline _ _ _ _)]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.descFactorial_le_pow m (S.card - 1)) (cash_nn _ _ _ _))
        (mul_le_mul_of_nonneg_left hb (decline_mem I e l i).1)
    apply le_of_mul_le_mul_left _ hM
    change M * (d * run I e (m + 1) U l) ≤ _
    rw [mul_left_comm, show M * run I e (m + 1) U l = ∑ i ∈ U, B i from run_mul I e hu l,
      ← sum_sdiff hs, mul_add]
    refine (add_le_add dummy active).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by
      convert bin_step I e S m l using 1
      ring) hM.le

end ProphetSeparation.Date

module

public import ProphetSeparation.Date.Projection
public import ProphetSeparation.Date.Slots
public import ProphetSeparation.Date.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform guarantees from positions to independent dates

Pad the instance by zero offers. The falling factorial counts the
distinct placements of its original identities in the padded order.
Its ratio to the count of all independent placements tends to one.
No pointwise simulation of positions by independent dates is assumed.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Date

open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable {m : ℕ} (I : Instance n)

theorem binSum_map (J : Instance m) (f : Fin n ↪ Fin m) (hf : ∀ i, J (f i) = I i)
    (e : FirstEligible m) :
    binSum J e (univ.map f) m 0 = binSum I (fun r i ↦ e r (f i)) univ m 0 := by
  simp only [binSum, term, sum_map, ← map_erase, prod_map, free, cash, decline, hf]

theorem padded (hn : 0 < n) (hm : n ≤ m) {b : ℝ} (hb : b < c_first) (hb0 : 0 ≤ b) :
    ∃ a : Rule n, (m.descFactorial n : ℝ) * (b * prophet I) ≤ (m : ℝ)^n * payment I a := by
  classical
  let f := Fin.castLEEmb hm
  let J : Instance m := Function.extend f I (fun _ ↦ Upper.sure 0 le_rfl)
  have hf (i) : J (f i) = I i := f.injective.extend_apply _ _ _
  have hz : ∀ i ∈ univ, i ∉ univ.map f → (J i).mean id = 0 := by
    intro i _ hi
    have h : ¬ ∃ j, f j = i := by simpa using hi
    simp [J, Function.extend_apply' _ _ _ h, Upper.sure, Law.mean]
  obtain ⟨e, he⟩ := position_guarantee J (hn.trans_le hm) hb
  have hr := run_bound J e m 0 univ (univ.map f) (by simp) (subset_univ _) hz
  rw [binSum_map I J f hf, card_map, card_univ, Fintype.card_fin] at hr
  rw [reward, play_eq_run, List.length_nil] at he
  refine ⟨_, le_trans ?_ (hr.trans (binSum_le_payment I _ hn (hn.trans_le hm)))⟩
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (prophet_sub I J f hn hf) hb0).trans he) (Nat.cast_nonneg _)

/-- Choose enough bins to keep a specified fraction of all placements. -/
theorem many_bins (hn : 0 < n) {c b : ℝ} (hc : c < b) (hb : 0 ≤ b) :
    ∃ m : ℕ, n ≤ m ∧ (m : ℝ)^n * c ≤ (m.descFactorial n : ℝ) * b := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (n : ℝ) (b * n * n / (b - c)))
  obtain ⟨hnm, h⟩ := max_lt_iff.mp hm
  have hnm' : n ≤ m := Nat.cast_le.mp hnm.le
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr (hn.trans_le hnm')
  have ha : -2 ≤ -((n : ℝ) / m) := by
    linarith [(div_le_one hp).mpr hnm.le]
  have hd : ((m : ℝ) - n)^n ≤ (m.descFactorial n : ℝ) := by
    rw [← Nat.cast_sub hnm', ← Nat.cast_pow]
    exact Nat.cast_le.mpr (le_trans (Nat.pow_le_pow_left (by omega) n)
      (Nat.pow_sub_le_descFactorial m n))
  refine ⟨m, hnm', ?_⟩
  have he : 1 + -((n : ℝ) / m) = (m - n : ℝ) / m := by field_simp; ring
  have hk := one_add_mul_le_pow ha n
  rw [he, div_pow] at hk
  have hv : c ≤ (1 + n * -((n : ℝ) / m)) * b := by
    field_simp
    linarith [(div_lt_iff₀ (sub_pos.mpr hc)).mp h]
  have hu := (hv.trans (mul_le_mul_of_nonneg_right
    (hk.trans (div_le_div_of_nonneg_right hd (pow_nonneg hp.le _))) hb))
  rwa [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hp _), mul_comm c] at hu

/-- Every strict lower estimate of the worst-case positional guarantee
on finite supports is achieved by an independent-date rule. -/
theorem position_to_date (hn : 0 < n) (I : Instance n) {c : ℝ} (hc : c < c_first) :
    ∃ a : Rule n, c * prophet I ≤ payment I a := by
  have hp : 0 < c_first := lt_of_lt_of_le
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) classical_le_c_first
  obtain ⟨b, hb, h⟩ := exists_between (max_lt hc hp)
  obtain ⟨m, hm, hk⟩ := many_bins hn (lt_of_le_of_lt (le_max_left _ _) hb)
    (lt_of_le_of_lt (le_max_right _ _) hb).le
  obtain ⟨a, ha⟩ := padded I hn hm h (lt_of_le_of_lt (le_max_right _ _) hb).le
  refine ⟨a, le_of_mul_le_mul_left ?_ (pow_pos (Nat.cast_pos.mpr (hn.trans_le hm)) n)⟩
  rw [← mul_assoc] at ha ⊢
  exact (mul_le_mul_of_nonneg_right hk (prophet_nn I hn)).trans ha

/-- Independent dates and positions give the same best worst-case
guarantee on finite supports, including instance-dependent seed mixtures. -/
theorem equivalence (c : ℝ) :
    c ≤ c_first ↔ ∀ b < c, ∀ {n : ℕ}, 0 < n → ∀ I : Instance n,
      ∃ a : Rule n, b * prophet I ≤ payment I a := by
  refine ⟨fun h _ hb _ hn I ↦ position_to_date hn I (hb.trans_le h), fun h ↦ ?_⟩
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ le_c_first fun hn I ↦ ?_
  obtain ⟨a, ha⟩ := h b hb hn I
  obtain ⟨e, he⟩ := date_to_position I a
  exact ⟨e, ha.trans he⟩

end ProphetSeparation.Date

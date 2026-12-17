module

public import ProphetSeparation.Calibration.MassSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Backwards recurrence for the residual clock

The knot certificate pays the secant whenever the trial is exceeded.
At and below the trial the stored ordinate applies directly.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Mass

open Set Rounding Clock

variable {H : ℕ → ℕ} {t : Context} {bins : List Token}

/-- Residual upper ordinate at one knot. -/
def ordinate (H : ℕ → ℕ) (i : ℕ) : ℝ := H i / S

theorem row_of_bins (hz : t.z ∈ Ioo (0 : ℝ) 1) (hq : t.q ∈ Ico (0 : ℝ) 1)
    (hc : bins.map Token.index = List.range 128)
    (hb : bins.all (fun a ↦ a.valid t) = true) : Row t.z t.a t.q (interp t.dp) := by
  have h (k : ℕ) (hk : k ≤ 127) : ∃ a ∈ bins, a.index = k := by
    apply List.mem_map.mp
    rw [hc, List.mem_range]
    omega
  let B (k : ℕ) := if hk : k ≤ 127 then (h k hk).choose.bin t else (h 0 (by decide)).choose.bin t
  refine make_row B hz hq (fun i _ ↦ ?_) ?_
  · unfold Context.dp S
    positivity
  intro k hk
  have ha := (h k hk).choose_spec
  have hi := ha.2
  have he := Token.certified hz (hi.trans_le hk) (List.all_eq_true.mp hb _ ha.1)
  simp only [B, dite_eq_left hk]
  rw [hi] at he
  exact ⟨he.1, rfl, rfl, by simp [Token.bin, hi], by simp [Token.bin, hi], he.2⟩

variable {n : ℕ} {I : Instance n} {w : Selector n} (s : Schedule I w (720 / 1000))

private theorem secant_step (hr : Row t.z t.a t.q (interp t.dp))
    (ha : t.a ≤ residual s t.z)
    (hnext : residual s ((t.n + 1 : ℝ) / 32) ≤ ordinate H (t.n + 1))
    (h : 1000 * t.value 128 + 128 * t.tilt * t.n * H (t.n + 1) ≤
      128 * (1000 + t.tilt * t.n) * H t.n) :
    residual s t.z ≤ ordinate H t.n := by
  have he := hr.secant ha (show t.z ≤ (t.n + 1 : ℝ) / 32 by unfold Context.z; linarith)
  rw [interp_one] at he
  have hq : 0 ≤ t.q * t.z := mul_nonneg hr.tilt.1 hr.knot.1.le
  have hh := (Nat.cast_le (α := ℝ)).mpr h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hh
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg
    (by norm_num : (0 : ℝ) < 1 / 32) hq)
  have hm := mul_le_mul_of_nonneg_left hnext hq
  unfold Context.dp Context.q Context.z ordinate at *
  simp only [S, Nat.cast_ofNat] at he hm ⊢
  linarith only [hh, hm, he]

/-- Use a single row, with the cap and trial alternatives included. -/
theorem AtKnot.step {i : ℕ} (h : AtKnot H i)
    (hn : residual s (((i + 1 : ℕ) : ℝ) / 32) ≤ ordinate H (i + 1)) :
    residual s (i / 32) ≤ ordinate H i := by
  obtain ⟨t, bins, rfl, header, hb⟩ := h
  simp only [Context.header, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at header
  obtain ⟨⟨⟨⟨hp, hu⟩, hq⟩, hc⟩, he⟩ := header
  have hz : t.z ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (Nat.cast_pos.mpr hp) (by norm_num), ?_⟩
    unfold Context.z
    linarith only [show (t.n : ℝ) < 32 by exact_mod_cast hu]
  rcases he with cap | ⟨trial, bound⟩
  · refine (residual_bounds s hz.1.le hz.2.le).2.trans ?_
    have hcap := (Nat.cast_le (α := ℝ)).mpr cap
    simp only [S, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Context.z, ordinate] at hcap ⊢
    linarith
  rcases le_total (residual s t.z) t.a with hl | hl
  · exact hl.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr trial) (Nat.cast_nonneg _))
  have ht : t.q ∈ Ico (0 : ℝ) 1 := by
    unfold Context.q
    exact ⟨by positivity, (div_lt_one (by norm_num)).mpr (by exact_mod_cast hq)⟩
  rw [Nat.cast_add, Nat.cast_one] at hn
  exact secant_step s (row_of_bins hz ht hc hb) hl hn bound

end ProphetSeparation.Calibration.Mass

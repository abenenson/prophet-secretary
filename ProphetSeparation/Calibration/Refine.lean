module

public import ProphetSeparation.Calibration.ShapeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transferring the finite shape iteration to an initial arc
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Shape

open Set Mass

open Clock Interpolation

variable {n : ℕ} {I : Instance n} {w : Selector n} {s : Schedule I w (720 / 1000)}

/-- Data of the normalized survival in score coordinates. The function
`f` is the derivative of its logarithm, `k` the total log variation and
`l` the survival at the crossing. -/
structure Profile (s : Schedule I w (720 / 1000)) where
  b : ℝ → ℝ
  f : ℝ → ℝ
  k : ℝ
  l : ℝ
  k_nonneg : 0 ≤ k
  lower : 7 / 25 * Real.exp k ≤ l
  upper : l ≤ 1
  cont : ContinuousOn b (Icc 0 1)
  pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x
  mono : MonotoneOn b (Icc 0 1)
  cont_f : ContinuousOn f (Icc 0 1)
  anti : AntitoneOn f (Icc 0 1)
  chord : ∀ x ∈ Icc (0 : ℝ) 1, Real.exp (-(k * (1 - x))) ≤ b x
  tail : ∀ x ∈ Icc (0 : ℝ) 1, Real.exp (-(∫ y in x..1, f y)) ≤ b x
  drift : ∀ x ∈ Icc (0 : ℝ) 1, ∀ v, 0 ≤ v → v ≤ l * (∫ y in (0 : ℝ)..x, b y) →
    f x ≤ speed s v

variable {P : Profile s} {i j k a r b : ℕ}

/-- Log-variation block, including both endpoints. -/
def InBlock (P : Profile s) (k : ℕ) : Prop :=
  (left k : ℝ) / 128 ≤ P.k ∧ P.k ≤ ((k : ℝ) + 1) / 128

theorem InBlock.terminal_le (hk : InBlock P k) : val (terminal k) ≤ P.l := by
  have hl : val (left k * S / 128) ≤ P.k := by
    have hd := div_down (left k * S) 128
    simp only [Nat.cast_mul, Nat.cast_ofNat, S] at hd
    refine le_trans ?_ hk.1
    simp only [val, S, Nat.cast_ofNat]
    linarith
  have hg := (growth_le _).trans (Real.exp_le_exp_of_le hl)
  unfold terminal
  refine (val_mono (min_le_right _ _)).trans (le_trans ?_ P.lower)
  have hd := div_down (7 * growth (left k * S / 128)) 25
  simp only [val, S, Nat.cast_mul, Nat.cast_ofNat] at hg hd ⊢
  linarith only [hg, hd]

theorem InBlock.start (hk : InBlock P k) (h : initial k a = true) : Lower P.b a := by
  rw [initial, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun i hi ↦ ?_⟩
  have he := val_mono (of_decide_eq_true (every_spec h.2 i hi))
  refine he.trans ((decay_le _).trans ((Real.exp_le_exp_of_le ?_).trans
    (P.chord _ (point_mem hi.le))))
  apply neg_le_neg
  refine (mul_le_mul_of_nonneg_right hk.2 (sub_nonneg.mpr (point_mem hi.le).2)).trans ?_
  have hd := div_up ((k+1)*(512-i)*S) (128*512) (by decide)
  simp only [Nat.cast_sub hi.le, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
    point, val, S] at hd ⊢
  linarith only [hd]

theorem InBlock.coord_le (hk : InBlock P k) (ha : Lower P.b a) (hi : i ≤ 512) :
    val (coord k a i) / 32 ≤ P.l * ∫ x in (0 : ℝ)..point i, P.b x := by
  have hl := (val_nonneg _).trans hk.terminal_le
  refine le_trans ?_ (mul_le_mul hk.terminal_le (ha.integral P.cont P.mono hi)
    (div_nonneg (val_nonneg _) (by norm_num)) hl)
  have hd := div_down (terminal k * entry a i * 32) (512 * S)
  simp only [val, coord, S, Nat.cast_mul, Nat.cast_ofNat] at hd ⊢
  linarith only [hd]

theorem knot_le (hi : i ≤ 32) : upperKnot i ≤ val (knot heights i) := by
  have hh := ordinate_le hi
  have hu : heights i ≤ S := by
    have hl := (div_le_iff₀ scale_pos).mp hh
    rw [one_mul] at hl
    exact Nat.cast_le.mp hl
  have hp : 0 < 25 * S - 18 * heights i := by unfold S at *; omega
  have hd := div_up (18 * S * S) _ hp
  have hx : 0 < 1 - 720 / 1000 * ordinate heights i := by linarith
  rw [upperKnot, div_le_iff₀ hx]
  rw [Nat.cast_sub (by omega : 18 * heights i ≤ 25 * S)] at hd
  simp only [Nat.cast_mul,
    Nat.cast_ofNat, val, knot, ordinate, S] at hd ⊢
  linarith only [hd]

theorem speed_at_grid (s : Schedule I w (720 / 1000)) {v : ℕ} (hv : v / S < 32) :
    speed s (val v / 32) ≤
      mix (val (v % S)) (val (knot heights (v / S))) (val (knot heights (v / S + 1))) := by
  have hr := Nat.mod_lt v (by decide : 0 < S)
  have hp : val (v % S) ∈ Icc (0 : ℝ) 1 :=
    ⟨val_nonneg _, (div_le_one scale_pos).mpr (Nat.cast_le.mpr hr.le)⟩
  have hl : 0 ≤ ((v / S : ℕ) : ℝ) / 32 := by positivity
  have hu : ((v / S : ℕ) : ℝ) / 32 ≤ ((v / S + 1 : ℕ) : ℝ) / 32 := by push_cast; linarith
  have he := speed_mix s hl hu hp
  have hw : mix (val (v % S)) (((v / S : ℕ) : ℝ) / 32) (((v / S + 1 : ℕ) : ℝ) / 32) =
      val v / 32 := by
    have hd := congrArg (Nat.cast (R := ℝ)) (Nat.div_add_mod' v S)
    simp only [mix, val, S, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hd ⊢
    linarith only [hd]
  rw [hw] at he
  exact he.trans (mix_mono hp ((speed_knot s hv.le).trans (knot_le hv.le))
    ((speed_knot s hv).trans (knot_le hv)))

theorem InBlock.rate_le (hk : InBlock P k) (ha : Lower P.b a) (hi : i < 512)
    (h : rate heights k a r i = true) :
    P.f (point i) + val (entry r (i + 1)) ≤ val (entry r i) := by
  simp only [rate, Bool.and_eq_true, decide_eq_true_eq] at h
  have hu := (P.drift _ (point_mem hi.le) _
    (div_nonneg (val_nonneg _) (by norm_num)) (hk.coord_le ha hi.le)).trans
      (speed_at_grid s h.1)
  have he := (Nat.cast_le (α := ℝ)).mpr h.2
  have hr := Nat.mod_lt (coord k a i) (by decide : 0 < S)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub hr.le] at he
  simp only [mix, val, S, Nat.cast_ofNat] at he hu ⊢
  linarith only [he, hu]

theorem InBlock.suffix (hk : InBlock P k) (ha : Lower P.b a)
    (h : ∀ j < 512, rate heights k a r j = true) (hi : i ≤ 512) :
    (∫ x in point i..1, P.f x) ≤ val (entry r i) / 512 := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [point_last, intervalIntegral.integral_same]
    exact div_nonneg (val_nonneg _) (by norm_num)
  | of_succ i hi ih =>
    have hl := point_mem hi.le
    have hu := point_mem (i := i+1) hi
    have he : point i ≤ point (i+1) := by rw [point_step]; linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (int_on P.cont_f hl.1 he hu.2)
      (int_on P.cont_f hu.1 hu.2 le_rfl)]
    linarith only [hk.rate_le ha hi (h i hi), ih, panel_le P.cont_f P.anti hi]

theorem InBlock.refine (hk : InBlock P k) (ha : Lower P.b a)
    (he : pass heights k a r b = true) : Lower P.b b := by
  rw [pass, Bool.and_eq_true, decide_eq_true_eq] at he
  have hl := every_spec he.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
  refine ⟨he.1, fun i hi ↦ ?_⟩
  rcases le_max_iff.mp (hl i hi).2 with h | h
  · exact (val_mono h).trans (ha.2 i hi)
  refine (val_mono h).trans ((decay_le _).trans ((Real.exp_le_exp_of_le ?_).trans
    (P.tail _ (point_mem hi.le))))
  apply neg_le_neg
  refine (hk.suffix ha (fun j hj ↦ (hl j hj).1) hi.le).trans ?_
  have hd := div_up (entry r i) 512 (by decide)
  simp only [val, S, Nat.cast_ofNat] at hd ⊢
  linarith only [hd]

theorem InBlock.sound (hk : InBlock P k) (he : ClosedBlock heights k) :
    61 / 100 ≤ (∫ x in (0 : ℝ)..1, P.b x) ∧
    (∫ x in (0 : ℝ)..1, (P.b x)⁻¹) ≤ 37 / 20 := by
  obtain ⟨a, h, hf⟩ := he
  have ha : Lower P.b a := by
    clear hf
    induction h with
    | start h => exact hk.start h
    | next _ h ih => exact hk.refine ih h
  exact ha.finish P.cont P.mono P.pos hf

end ProphetSeparation.Calibration.Shape

module

public import ProphetSeparation.Calibration.Availability
import Mathlib.Order.Monotone.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine pieces on a finite grid

The same constant-slope property controls interpolation, exact
trapezoid integration and differentiation inside a mesh interval.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration


open Set

open intervalIntegral Interpolation Filter
open scoped Topology

/-- The increments of f on the interval have fixed slope v. -/
def Straight (f : ℝ → ℝ) (a b v : ℝ) : Prop :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f y - f x = v * (y - x)

variable {f : ℝ → ℝ} {a b c d v x : ℝ}

namespace Straight

variable (h : Straight f a b v)
include h

theorem mono (ha : a ≤ c) (hb : d ≤ b) : Straight f c d v :=
  fun _ hx _ hy ↦ h _ (Icc_subset_Icc ha hb hx) _ (Icc_subset_Icc ha hb hy)

theorem eq (hx : x ∈ Icc a b) : f x = f a + v * (x - a) :=
  (sub_eq_iff_eq_add'.mp (h a ⟨le_rfl, hx.1.trans hx.2⟩ x hx))

theorem continuousOn : ContinuousOn f (Icc a b) := by
  have hc : Continuous (fun z ↦ f a + v * (z - a)) :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  exact hc.continuousOn.congr (fun _ hx ↦ h.eq hx)

theorem deriv (hx : x ∈ Ioo a b) : HasDerivAt f v x := by
  have he : HasDerivAt (fun z ↦ f a + v * (z - a)) v x := by
    simpa using ((((hasDerivAt_id' x).sub_const a).const_mul v).const_add (f a))
  apply he.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with z hz using h.eq hz

theorem anti (hv : v ≤ 0) : AntitoneOn f (Icc a b) := by
  intro x hx y hy hxy
  exact sub_nonpos.mp ((h x hx y hy).trans_le (mul_nonpos_of_nonpos_of_nonneg hv
    (sub_nonneg.mpr hxy)))

theorem interpolate {p y : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) :
    f (mix p x y) = mix p (f x) (f y) := by
  have ht : mix p x y ∈ Icc a b := by
    constructor
    · simpa [mix_eq] using mix_mono hp hx.1 hy.1
    simpa [mix_eq] using mix_mono hp hx.2 hy.2
  rw [h.eq ht, h.eq hx, h.eq hy]
  unfold mix
  ring

theorem area (hab : a ≤ b) :
    (∫ z in a..b, f z) = (b - a) * (f a + f b) / 2 := by
  have he : (∫ z in a..b, f z) = ∫ z in a..b, f a + v * (z - a) := by
    apply integral_congr
    rw [uIcc_of_le hab]
    exact fun _ hz ↦ h.eq hz
  have ht : (∫ z in a..b, z) = b ^ 2 / 2 - a ^ 2 / 2 := by
    rw [← areaTo_id, ← areaTo_id, areaTo_sub continuous_id]
    rfl
  have hj : Continuous (fun z : ℝ ↦ z - a) := continuous_id.sub continuous_const
  rw [he, integral_add intervalIntegrable_const ((hj.intervalIntegrable _ _).const_mul _),
    integral_const_mul, integral_sub (f := fun z ↦ z) (continuous_id.intervalIntegrable _ _)
      intervalIntegrable_const, ht, integral_const, integral_const, smul_eq_mul, smul_eq_mul,
    h.eq (show b ∈ Icc a b from ⟨hab, le_rfl⟩)]
  ring

end Straight

variable {u : ℕ → ℝ} {n : ℕ}

theorem join_continuous (hu : Monotone u)
    (hf : ∀ i < n, ContinuousOn f (Icc (u i) (u (i + 1)))) :
    ContinuousOn f (Icc (u 0) (u n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Icc_union_Icc_eq_Icc (hu (Nat.zero_le n)) (hu (Nat.le_succ n))]
    exact (ih fun _ hi ↦ hf _ (Nat.lt_succ_of_lt hi)).union_of_isClosed
      (hf n (Nat.lt_succ_self n)) isClosed_Icc isClosed_Icc

theorem join_anti (hu : Monotone u)
    (hf : ∀ i < n, AntitoneOn f (Icc (u i) (u (i + 1)))) :
    AntitoneOn f (Icc (u 0) (u n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hl := hu (Nat.zero_le n)
    have hr := hu (Nat.le_succ n)
    rw [← Icc_union_Icc_eq_Icc hl hr]
    exact (ih fun _ hi ↦ hf _ (Nat.lt_succ_of_lt hi)).union_right
      (hf n (Nat.lt_succ_self n)) (isGreatest_Icc hl) (isLeast_Icc hr)

theorem grid_case (hn : 0 < n) (hx : x ∈ Icc (u 0) (u n)) :
    ∃ i < n, x ∈ Icc (u i) (u (i + 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases le_or_gt (u n) x with h | h
    · exact ⟨n, Nat.lt_succ_self _, h, hx.2⟩
    have hp : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact h.not_ge hx.1)
    obtain ⟨i, hi, ht⟩ := ih hp ⟨hx.1, h.le⟩
    exact ⟨i, Nat.lt_succ_of_lt hi, ht⟩

end ProphetSeparation.Calibration

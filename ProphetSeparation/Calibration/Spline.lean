module

public import ProphetSeparation.Calibration.Straight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous extension of the 32-piece polygon

Freeze the knot values beyond both endpoints. The resulting
formula is valid on closed grid intervals, so either adjacent
interval can supply the value at a shared endpoint.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration


open Set

open Interpolation

/-- A primary time knot. -/
def tick (i : ℕ) : ℝ := i / 32

/-- The constant extension of the linear interpolant. -/
def spline (f : ℕ → ℝ) (x : ℝ) := polygon f (min (max x 0) 1)

/-- Slope of the specified piece. -/
def rise (f : ℕ → ℝ) (i : ℕ) := 32 * (f (i + 1) - f i)

variable {i j : ℕ} {x : ℝ}

theorem tick_mono : Monotone tick :=
  fun _ _ h ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem tick_sub (hi : i < 32) : Icc (tick i) (tick (i+1)) ⊆ Icc (0 : ℝ) 1 := by
  have ht := tick_mono hi
  rw [show tick 32 = 1 by norm_num [tick]] at ht
  exact Icc_subset_Icc (show 0 ≤ tick i by unfold tick; positivity) ht

theorem spline_eq (f : ℕ → ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : spline f x = polygon f x := by
  rw [spline, max_eq_left hx.1, min_eq_left hx.2]

theorem spline_piece (f : ℕ → ℝ) (hi : i < 32) (hx : x ∈ Icc (tick i) (tick (i+1))) :
    spline f x = mix (32 * x - i) (f i) (f (i+1)) := by
  have hu := tick_sub hi hx
  rw [spline_eq f hu, polygon]
  obtain ⟨ha, hb⟩ := within_slab hu
  obtain ⟨hl, hr⟩ := hx
  unfold tick at hl hr
  push_cast at hr
  rcases lt_trichotomy (slab x) i with h | h | h
  · have he : (slab x : ℝ) + 1 ≤ i := by exact_mod_cast h
    have ht : slab x + 1 = i := by
      have hs : (i : ℝ) ≤ slab x + 1 := by linarith
      exact le_antisymm h (by exact_mod_cast hs)
    rw [show 32 * x - slab x = 1 by linarith, show 32 * x - i = 0 by linarith, ht]
    simp [mix]
  · rw [h]
  have he : (i : ℝ) + 1 ≤ slab x := by exact_mod_cast h
  have ht : i + 1 = slab x := by
    have hs : (slab x : ℝ) ≤ i + 1 := by linarith
    exact le_antisymm h (by exact_mod_cast hs)
  rw [show 32 * x - slab x = 0 by linarith, show 32 * x - i = 1 by linarith, ht]
  simp [mix]

theorem spline_knot (f : ℕ → ℝ) (hi : i ≤ 32) : spline f (tick i) = f i := by
  rcases hi.eq_or_lt with rfl | h
  · rw [spline_piece f (i := 31) (by decide) (right_mem_Icc.mpr (tick_mono (by decide)))]
    norm_num [tick, mix]
  rw [spline_piece f h (left_mem_Icc.mpr (tick_mono (Nat.le_succ i)))]
  unfold tick mix
  ring

theorem spline_straight (f : ℕ → ℝ) (hi : i < 32) :
    Straight (spline f) (tick i) (tick (i+1)) (rise f i) := by
  intro x hx y hy
  rw [spline_piece f hi hx, spline_piece f hi hy]
  unfold rise mix
  ring

theorem spline_cont (f : ℕ → ℝ) : Continuous (spline f) := by
  have hc := join_continuous (u := tick) (n := 32) tick_mono
    (fun _ hi ↦ (spline_straight f hi).continuousOn)
  rw [show tick 0 = 0 by norm_num [tick], show tick 32 = 1 by norm_num [tick]] at hc
  have hj : ContinuousOn (polygon f) (Icc 0 1) :=
    hc.congr fun _ hx ↦ (spline_eq f hx).symm
  exact hj.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
    fun _ ↦ ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

theorem spline_anti {f : ℕ → ℝ} (hf : ∀ i < 32, f (i+1) ≤ f i) :
    Antitone (spline f) := by
  have ha := join_anti (u := tick) (n := 32) tick_mono (fun i hi ↦
    (spline_straight f hi).anti (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (sub_nonpos.mpr (hf i hi))))
  rw [show tick 0 = 0 by norm_num [tick], show tick 32 = 1 by norm_num [tick]] at ha
  have he (x : ℝ) : min (max x 0) 1 ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  intro x y hxy
  have hh := ha (he x) (he y) (min_le_min (max_le_max hxy le_rfl) le_rfl)
  rwa [spline_eq _ (he x), spline_eq _ (he y)] at hh

theorem spline_bounds {f : ℕ → ℝ} {a b : ℝ} (hf : ∀ i ≤ 32, f i ∈ Icc a b) (x : ℝ) :
    spline f x ∈ Icc a b := by
  let z := min (max x 0) 1
  have hz : z ∈ Icc (0 : ℝ) 1 := ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have hi := slab_le z
  have ha := hf (slab z) (by omega)
  have hb := hf (slab z + 1) (by omega)
  change mix (32 * z - slab z) (f (slab z)) (f (slab z + 1)) ∈ Icc a b
  constructor
  · simpa [mix_eq] using mix_mono (within_slab hz) ha.1 hb.1
  simpa [mix_eq] using mix_mono (within_slab hz) ha.2 hb.2

/-- Drift determined by a decreasing polygon. -/
def polygonDrift (f : ℕ → ℝ) (ha : ∀ i < 32, f (i+1) ≤ f i)
    (hb : ∀ i ≤ 32, f i ∈ Icc (0 : ℝ) (261 / 100)) : Drift where
  G := spline f
  T z := areaTo (spline f) (max z 0)
  cont := (spline_cont f).continuousOn
  anti := (spline_anti ha).antitoneOn _
  bounds z _ := spline_bounds hb z
  integral _ hz := by rw [max_eq_left hz]; rfl
  left _ hz := by rw [max_eq_right hz, areaTo_zero]

end ProphetSeparation.Calibration

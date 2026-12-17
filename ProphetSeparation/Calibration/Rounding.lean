module

public import ProphetSeparation.Calibration.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rounding both ends of a mass interval with one shift

The expectation of a discrete potential at a randomly rounded point is
its linear interpolation. Splitting according to the order of the two
fractional parts gives the same proof with three deterministic weights.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Rounding

open Set Interpolation

/-- Left bin index, taking the last bin at mass one. -/
def idx (x : ℝ) : ℕ := min ⌊128 * x⌋₊ 127

/-- Relative position within the chosen bin. -/
def frac (x : ℝ) : ℝ := 128 * x - idx x

/-- Potential with the discrete DP values in units of one mass bin. -/
def interp (D : ℕ → ℝ) (x : ℝ) : ℝ :=
  mix (frac x) (D (idx x)) (D (idx x + 1)) / 128

/-- Cost at a rounded edge. The corresponding bin is either the integer
length or the preceding one. -/
def Edges (D : ℕ → ℝ) (c : ℝ) (k i : ℕ) : Prop :=
  ∀ j, j + k ≤ i → i ≤ j + k + 1 → ((i : ℝ) - j) * c ≤ D i - D j

variable {m v c : ℝ} {i j k : ℕ} {D : ℕ → ℝ}

theorem idx_le (m : ℝ) : idx m ≤ 127 := min_le_right _ _

theorem frac_mem (hm : m ∈ Icc (0 : ℝ) 1) : frac m ∈ Icc (0 : ℝ) 1 := by
  have h := Nat.floor_le (show 0 ≤ 128 * m by linarith [hm.1])
  have hu := Nat.lt_floor_add_one (128 * m)
  unfold frac idx
  rw [Nat.cast_min, Nat.cast_ofNat]
  constructor
  · exact sub_nonneg.mpr ((min_le_left _ _).trans h)
  · rw [sub_le_iff_le_add', ← min_add_add_right]
    exact le_min hu.le (by linarith [hm.2])

theorem in_bin (hm : m ∈ Icc (0 : ℝ) 1) :
    m ∈ Icc ((idx m : ℝ) / 128) (((idx m : ℝ) + 1) / 128) := by
  obtain ⟨hl, hu⟩ := frac_mem hm
  unfold frac at hl hu
  constructor <;> linarith

theorem interp_nonneg (hd : ∀ i ≤ 128, 0 ≤ D i) (hm : m ∈ Icc (0 : ℝ) 1) :
    0 ≤ interp D m := by
  have h := idx_le m
  have he := mix_mono (frac_mem hm) (hd (idx m) (by omega)) (hd (idx m + 1) (by omega))
  exact div_nonneg (by simpa [mix] using he) (by norm_num)

theorem interp_one (D : ℕ → ℝ) : interp D 1 = D 128 / 128 := by
  norm_num [interp, mix, frac, idx]

private theorem weighted {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hl : k ≤ (i : ℝ) + a - (j + b)) (hu : (i : ℝ) + a - (j + b) ≤ k + 1)
    (h : Edges D c k i) (h' : Edges D c k (i+1)) :
    ((i : ℝ) + a - (j + b)) * c ≤
      mix a (D i) (D (i + 1)) - mix b (D j) (D (j + 1)) := by
  unfold mix
  have lo : j + k ≤ i + 1 := by
    exact_mod_cast (show (j : ℝ) + k ≤ i + 1 by linarith [ha.2, hb.1])
  have hi : i ≤ j + k + 2 := by
    exact_mod_cast (show (i : ℝ) ≤ j + k + 2 by linarith [ha.1, hb.2])
  rcases lt_trichotomy a b with hab | rfl | hab
  · have h₁ : j + k < i := by
      exact_mod_cast (show (j : ℝ) + k < i by linarith)
    by_cases h₂ : i ≤ j + k + 1
    · have h0 := mul_le_mul_of_nonneg_left (h j (by omega) h₂) (sub_nonneg.mpr hb.2)
      have h1 := mul_le_mul_of_nonneg_left (h (j+1) (by omega) (by omega)) (sub_nonneg.mpr hab.le)
      have h2 := mul_le_mul_of_nonneg_left (h' (j+1) (by omega) (by omega)) ha.1
      push_cast at h0 h1 h2
      linarith only [h0, h1, h2]
    · have he : i = j + k + 2 := by omega
      have he' : (i : ℝ) = j + k + 2 := by exact_mod_cast he
      have ha0 : a = 0 := by linarith [ha.1, hb.2]
      have hb1 : b = 1 := by linarith [ha.1, hb.2]
      rw [ha0, hb1]
      have he₁ := h (j+1) (by omega) (by omega)
      push_cast at he₁
      linarith only [he₁]
  · have h₁ : j + k ≤ i := by
      exact_mod_cast (show (j : ℝ) + k ≤ i by linarith)
    have h₂ : i ≤ j + k + 1 := by
      exact_mod_cast (show (i : ℝ) ≤ j + k + 1 by linarith)
    have h0 := mul_le_mul_of_nonneg_left (h j h₁ h₂) (sub_nonneg.mpr ha.2)
    have h1 := mul_le_mul_of_nonneg_left (h' (j+1) (by omega) (by omega)) ha.1
    push_cast at h1
    linarith only [h0, h1]
  · have h₁ : i < j + k + 1 := by
      exact_mod_cast (show (i : ℝ) < j + k + 1 by linarith)
    by_cases h₂ : j + k ≤ i
    · have h0 := mul_le_mul_of_nonneg_left (h j h₂ (by omega)) (sub_nonneg.mpr ha.2)
      have h1 := mul_le_mul_of_nonneg_left (h' j (by omega) (by omega)) (sub_nonneg.mpr hab.le)
      have h2 := mul_le_mul_of_nonneg_left (h' (j+1) (by omega) (by omega)) hb.1
      push_cast at h0 h1 h2
      linarith only [h0, h1, h2]
    · have he : i + 1 = j + k := by omega
      have he' : (i : ℝ) + 1 = j + k := by exact_mod_cast he
      have ha1 : a = 1 := by linarith [ha.2, hb.1]
      have hb0 : b = 0 := by linarith [ha.2, hb.1]
      rw [ha1, hb0]
      have he₁ := h' j (by omega) (by omega)
      push_cast at he₁
      linarith only [he₁]

/-- An edge test on the two neighboring starting indices suffices at all real masses. -/
theorem interp_step (hv : 0 < v) (hm : v ≤ m) (hu : m ≤ 1)
    (h : Edges D c (idx v) (idx m)) (h' : Edges D c (idx v) (idx m + 1)) :
    v * c ≤ interp D m - interp D (m - v) := by
  have hv' := frac_mem (show v ∈ Icc (0 : ℝ) 1 from ⟨hv.le, hm.trans hu⟩)
  have hm' := frac_mem (show m ∈ Icc (0 : ℝ) 1 from ⟨hv.le.trans hm, hu⟩)
  have hb := frac_mem (show m - v ∈ Icc (0 : ℝ) 1 from
    ⟨sub_nonneg.mpr hm, (sub_le_self _ hv.le).trans hu⟩)
  have he : (idx m : ℝ) + frac m - (idx (m-v) + frac (m-v)) = 128 * v := by
    unfold frac
    ring
  have ha := weighted hm' hb (j := idx (m-v))
    (by rw [he]; exact sub_nonneg.mp hv'.1)
    (by rw [he]; unfold frac at hv'; linarith [hv'.2]) h h'
  rw [he] at ha
  unfold interp
  linarith only [ha]

/-- Data obligations on the two candidate lengths for one winner-mass bin. -/
def Certified (B : Bin) (q : ℝ) (D : ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ i ≤ 128, ∃ y, 0 ≤ y ∧ B.extended y * (min (i + 1) 128 : ℕ) ≤ B.z * 128 ∧
    Edges D (B.unitCost q y) k i

variable {B : Bin} {q : ℝ}

theorem edges_mono (h : Edges D c k i) {d : ℝ} (hd : d ≤ c) : Edges D d k i := by
  intro j hj hu
  have hji : j ≤ i := by omega
  exact (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr (Nat.cast_le.mpr hji))).trans (h j hj hu)

private theorem common (h : Certified B q D k) (hB : B.Valid)
    (hm : m ∈ Ioc (0 : ℝ) 1) (hi : idx m ≤ i) (hi' : i ≤ 128) :
    ∃ y, 0 ≤ y ∧ B.extended y ≤ B.z / m ∧ Edges D (B.unitCost q y) k i := by
  obtain ⟨y, hy, he, hs⟩ := h i hi'
  refine ⟨y, hy, ?_, hs⟩
  have hu := (in_bin ⟨hm.1.le, hm.2⟩).2
  have hle : 128 * m ≤ (min (i + 1) 128 : ℕ) := by
    rw [Nat.cast_min, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    exact le_min (by linarith [show (idx m : ℝ) ≤ i by exact_mod_cast hi]) (by linarith [hm.2])
  rcases le_total (B.extended y) 0 with hn | hn
  · exact hn.trans (div_nonneg hB.knot.1.le hm.1.le)
  apply (le_div_iff₀ hm.1).mpr
  linarith only [he, mul_le_mul_of_nonneg_left hle hn]

/-- Take the larger of the two inverse witnesses. The unit charge only decreases. -/
theorem pays (h : Certified B q D (idx v)) (hB : B.Valid)
    (hq : q ∈ Ico (0 : ℝ) 1) (hv : 0 < v) : B.Pays q v (interp D) := by
  intro m hm hu
  have hmem : m ∈ Ioc (0 : ℝ) 1 := ⟨hv.trans_le hm, hu⟩
  have hi := idx_le m
  obtain ⟨x, hx, he, hs⟩ := common h hB hmem le_rfl (by omega)
  obtain ⟨y, hy, hf, ht⟩ := common h hB hmem (Nat.le_succ _) (by omega)
  have ha := sub_nonneg.mpr ((mul_le_of_le_one_right hq.1 hB.slope.2).trans hq.2.le)
  rcases le_total x y with hxy | hyx
  · refine ⟨y, hy, hf, interp_step hv hm hu (edges_mono hs ?_) ht⟩
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hxy ha)
  · refine ⟨x, hx, he, interp_step hv hm hu hs (edges_mono ht ?_)⟩
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hyx ha)

/-- Assemble the 128 bins into a real row certificate. -/
theorem make_row (bins : ℕ → Bin) {z a : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ico (0 : ℝ) 1) (hd : ∀ i ≤ 128, 0 ≤ D i)
    (hb : ∀ k ≤ 127, (bins k).Valid ∧ (bins k).z = z ∧ (bins k).a = a ∧
      (bins k).lo = k / 128 ∧ (bins k).hi = (k + 1 : ℝ) / 128 ∧ Certified (bins k) q D k) :
    Row z a q (interp D) := by
  refine ⟨hz, hq, fun m h₀ h₁ ↦ interp_nonneg hd ⟨h₀, h₁⟩, ?_⟩
  intro v hv
  obtain ⟨hB, he, hf, hl, hu, hc⟩ := hb _ (idx_le v)
  exact ⟨_, hB, he, hf, by rw [hl, hu]; exact in_bin ⟨hv.1.le, hv.2⟩, pays hc hB hq hv.1⟩

end ProphetSeparation.Calibration.Rounding

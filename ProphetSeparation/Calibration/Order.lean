module

public import ProphetSeparation.Calibration.Curve
public import ProphetSeparation.Chain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From bin witnesses to the residual secant

Use the logarithmic supporting-line lemma for partitions. The slope is
zero for a label that always activates, avoiding the logarithm at zero.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration

open Clock Interpolation Set Finset

variable {n : ℕ} {I : Instance n} {w : Selector n}
    (s : Schedule I w (720 / 1000))

/-- Upper charge per unit of active winning mass. -/
def Bin.unitCost (B : Bin) (q x : ℝ) := 1 + q * B.c - (1 - q * B.b) * x

/-- The potential increment pays the lower inverse witness at mass `m`. -/
def Bin.Pays (B : Bin) (q v : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ m, v ≤ m → m ≤ 1 → ∃ y, 0 ≤ y ∧ B.extended y ≤ B.z / m ∧
    v * B.unitCost q y ≤ F m - F (m - v)

/-- Label charge entering the trial row. -/
def charge (i : Fin n) (z q : ℝ) := excess s i z + q * z * loadAt s i z

private theorem log_line {v m p : ℝ} (hv : 0 < v) (hm : v < m) (hp : p < 1) :
    v / m - p ≤ (1 - p) * (Real.log m - Real.log (m - v) + Real.log (1 - p)) := by
  have h1 := sub_pos.mpr hp
  have h2 := sub_pos.mpr hm
  have h3 := hv.trans hm
  have he := Real.log_le_sub_one_of_pos (div_pos h2 (mul_pos h3 h1))
  rw [Real.log_div h2.ne' (mul_pos h3 h1).ne', Real.log_mul h3.ne' h1.ne'] at he
  have hf := mul_le_mul_of_nonneg_left he h1.le
  rw [mul_sub _ _ 1, div_mul_eq_div_div, mul_div_cancel₀ _ h1.ne'] at hf
  rw [sub_div, div_self h3.ne'] at hf
  linarith

private theorem support_of_line {v p k c : ℝ} {F : ℝ → ℝ} (hv : 0 < v) (hp : p ≤ 1)
    (hk : 0 < k) (h : ∀ m, v ≤ m → m ≤ 1 → c - (F m - F (m - v)) ≤ k * (v / m - p)) :
    Chain.Support (fun m ↦ m - F m) v (1 - p) (v - c) (k * (1 - p)) := by
  refine ⟨hv.le, sub_nonneg.mpr hp, mul_nonneg hk.le (sub_nonneg.mpr hp),
    fun hpos ↦ pos_of_mul_pos_right hpos hk.le, ?_, ?_⟩
  · intro he m hm hu
    have he' := (mul_eq_zero.mp he).resolve_left hk.ne'
    have hle := (div_le_one (hv.trans_le hm)).mpr hm
    have hn := mul_nonpos_of_nonneg_of_nonpos hk.le
      (show v / m - p ≤ 0 by linarith only [he', hle])
    linarith only [h m hm hu, hn]
  · intro ht m hm hu
    have hl := sub_pos.mp (pos_of_mul_pos_right ht hk.le)
    have hh := mul_le_mul_of_nonneg_left (log_line hv hm hl) hk.le
    linarith only [hh, h m hm.le hu]

variable {s} {i : Fin n} {B : Bin} {q x : ℝ} {F : ℝ → ℝ}

theorem Bin.Applies.charge_le (h : Bin.Applies s B i)
    (hx : s.part (timeAt s B.z) i = s.bid (timeAt s B.z) i * x) (hq : 0 ≤ q) :
    charge s i B.z q ≤ s.bid (timeAt s B.z) i * B.unitCost q x := by
  have hu := h.past hx
  rw [div_right_comm] at hu
  have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ h.active).mp hu) hq
  rw [charge, loadAt, excess_eq, hx, Bin.unitCost]
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

private theorem line_cost {v p z c m x y : ℝ} (hv : 0 < v)
    (ha : 0 < 1 - q * B.b) (hd : 0 < B.slopeAt x)
    (hc : c ≤ v * B.unitCost q x) (he : v * B.unitCost q y ≤ F m - F (m - v))
    (hl : B.slopeAt x * (y - x) ≤ z / m - z * p / v) :
    c - (F m - F (m - v)) ≤ (1 - q * B.b) * z / B.slopeAt x * (v / m - p) := by
  have hu := mul_le_mul_of_nonneg_left hl hv.le
  rw [mul_sub v (z / m), mul_div_cancel₀ _ hv.ne'] at hu
  refine le_trans (sub_le_sub hc he) ?_
  unfold Bin.unitCost
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  have hh := mul_le_mul_of_nonneg_left hu ha.le
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

/-- Charge support for a positive label. The slope may vanish when the
active probability equals one. -/
theorem Bin.Applies.support (h : Bin.Applies s B i)
    (hq : q ∈ Ico (0 : ℝ) 1) (hp : B.Pays q (s.bid (timeAt s B.z) i) F) :
    ∃ r, Chain.Support (fun m ↦ m - F m) (s.bid (timeAt s B.z) i)
      (1 - rate I s.x i (timeAt s B.z))
      (s.bid (timeAt s B.z) i - charge s i B.z q) r := by
  let x := s.part (timeAt s B.z) i / s.bid (timeAt s B.z) i
  have hx : s.part (timeAt s B.z) i = s.bid (timeAt s B.z) i * x :=
    (mul_div_cancel₀ _ h.active.ne').symm
  have hd := h.toValid.slope_pos (h.share_mem hx)
  have ha := sub_pos.mpr ((mul_le_of_le_one_right hq.1 h.slope.2).trans_lt hq.2)
  refine ⟨_, support_of_line h.active (s.rate_le_one _ _)
    (div_pos (mul_pos ha h.knot.1) hd) ?_⟩
  intro m hm hu
  obtain ⟨y, hy, he, hc⟩ := hp m hm hu
  exact line_cost h.active ha hd (h.charge_le hx hq.1) hc
    ((h.toValid.support (h.share_mem hx) hy).trans (sub_le_sub he (h.curve_bound hx)))

/-- A row certificate supplies one payable bin for each positive winner mass. -/
structure Row (z a q : ℝ) (F : ℝ → ℝ) : Prop where
  knot : z ∈ Ioo (0 : ℝ) 1
  tilt : q ∈ Ico (0 : ℝ) 1
  nonneg : ∀ m, 0 ≤ m → m ≤ 1 → 0 ≤ F m
  bin : ∀ v ∈ Ioc (0 : ℝ) 1, ∃ B : Bin, B.Valid ∧ B.z = z ∧ B.a = a ∧
    v ∈ Icc B.lo B.hi ∧ B.Pays q v F

variable {z a : ℝ}

private theorem empty_charge (i : Fin n) (hz : 0 < z)
    (hb : s.bid (timeAt s z) i = 0) : charge s i z q = 0 := by
  have h := s.part_le_bid (by norm_num) i (timeAt_nonneg s z)
  rw [hb, Schedule.part, mul_div_assoc] at h
  have hu := hz.trans_le (coord_le_own s i hz.le)
  have hr := rate_nonneg I s.x i (timeAt s z)
  have he : rate I s.x i (timeAt s z) = 0 :=
    le_antisymm (le_of_mul_le_mul_right (by rw [zero_mul]; exact h) hu) hr
  simp [charge, excess_eq, hb, Schedule.part, loadAt, he]

theorem Row.support (h : Row z a q F) (ht : a ≤ residual s z) (i : Fin n) :
    ∃ r, Chain.Support (fun m ↦ m - F m) (s.bid (timeAt s z) i)
      (1 - rate I s.x i (timeAt s z)) (s.bid (timeAt s z) i - charge s i z q) r := by
  rcases (s.bid_nonneg (timeAt s z) i).eq_or_lt with he | hv
  · rw [empty_charge i h.knot.1 he.symm, ← he]
    refine ⟨0, le_rfl, sub_nonneg.mpr (s.rate_le_one _ _), le_rfl,
      fun h0 ↦ False.elim (lt_irrefl _ h0), ?_, fun h0 ↦ False.elim (lt_irrefl _ h0)⟩
    simp
  obtain ⟨B, hb, rfl, rfl, hm, hp⟩ := h.bin _ ⟨hv,
    (s.bid_le_rate _ _).trans (s.rate_le_one _ _)⟩
  exact Bin.Applies.support (s := s) (i := i) ⟨hb, ht, hv, hm⟩ h.tilt hp

/-- A row pays for the tilted residual at the trial crossing. -/
theorem Row.budget (h : Row z a q F) (ht : a ≤ residual s z) :
    residual s z + q * z * (∑ i, loadAt s i z) ≤ F 1 := by
  choose p hp using h.support ht
  have he := Chain.endpoint (fun m hm hu ↦ sub_le_self m (h.nonneg m hm hu))
    hp (s.subset_bound (timeAt s z))
  simp only [charge, sum_sub_distrib, sum_add_distrib, ← mul_sum] at he
  unfold residual
  linarith only [he]

/-- Take a forward secant to eliminate the slope from the budget. -/
theorem Row.secant (h : Row z a q F) (ht : a ≤ residual s z)
    {u : ℝ} (hu : z ≤ u) :
    (u - z + q * z) * residual s z ≤ (u - z) * F 1 + q * z * residual s u := by
  have hn := h.knot.1.le
  have hg := mul_le_mul_of_nonneg_left (h.budget ht) (sub_nonneg.mpr hu)
  have hs := mul_le_mul_of_nonneg_left (residual_tangent s hn (hn.trans hu))
    (mul_nonneg h.tilt.1 hn)
  linarith only [hg, hs]

end ProphetSeparation.Calibration

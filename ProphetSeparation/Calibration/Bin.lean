module

public import ProphetSeparation.Calibration.Future
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mass-bin estimates at a clock knot

A row fixes the knot z and trial residual a. Each winner-mass bin has
its own past tangent t and future fraction q.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration

open Clock Interpolation Set Finset

variable {n : ℕ} {I : Instance n} {w : Selector n}
    (s : Schedule I w (720 / 1000))

/-- Parameters of one bin of the active winner mass. -/
structure Bin where
  z : ℝ
  a : ℝ
  lo : ℝ
  hi : ℝ
  t : ℝ
  q : ℝ

namespace Bin

variable (B : Bin)

/-- Lower bound on the scaled active winner mass. -/
def k : ℝ := 720 / 1000 * B.lo

/-- Maximum length of the remaining arc in mass coordinates. -/
def U : ℝ := max (1 - B.z / (1 - B.k / 2)) 0

/-- Lower bound on remaining rival mass. -/
def e : ℝ := max (B.a - B.hi * B.U) 0

/-- Upper denominator for the past correction. -/
def R : ℝ := 1 - 720 / 1000 * B.a - 720 / 1000 * B.z * B.e / (3 * (1 - B.z))

/-- Slope of the past tangent. -/
def b : ℝ := 1 - B.k * B.t

/-- Intercept of the past tangent. -/
def c : ℝ := B.k * B.t ^ 2 * B.R / 2

/-- Constant coefficient in the denominator of the survival bound. -/
def r : ℝ :=
  1 - 720 / 1000 * B.q * B.a +
    720 / 1000 * B.q ^ 2 * B.U * (1 - B.a - B.lo) / (2 * B.z)

/-- Linear coefficient per unit of remaining score. -/
def tilt : ℝ := B.q + B.q ^ 2 * B.U / (2 * B.z)

/-- Linear coefficient in the denominator of the survival bound. -/
def d : ℝ := B.k * B.tilt

/-- Upper estimate for this label's survival. -/
def cap (x : ℝ) : ℝ := 1 - B.k * (1 - x) / (B.r + B.d * (1 - x))

/-- Quadratic-over-linear comparison for the probability-to-score ratio. -/
def curve (x : ℝ) : ℝ := B.cap x * (B.b * x + B.c)

/-- Side conditions for a bin. -/
structure Valid : Prop where
  knot : B.z ∈ Ioo (0 : ℝ) 1
  mass : 0 ≤ B.lo
  mass_hi : B.hi ≤ 1
  fraction : B.q ∈ Icc (0 : ℝ) 1
  pos : 0 < B.r
  margin : B.k < B.r + B.d
  slope : B.b ∈ Ioc (0 : ℝ) 1
  offset : 0 ≤ B.c

/-- Application of the bin to a particular active label. -/
structure Applies (i : Fin n) : Prop extends B.Valid where
  trial : B.a ≤ residual s B.z
  active : 0 < s.bid (timeAt s B.z) i
  bounds : s.bid (timeAt s B.z) i ∈ Icc B.lo B.hi

variable {s B} {i : Fin n}

theorem Valid.k_nonneg (h : B.Valid) : 0 ≤ B.k :=
  mul_nonneg (by norm_num) h.mass

theorem Valid.tilt_nonneg (h : B.Valid) : 0 ≤ B.tilt :=
  add_nonneg h.fraction.1 (div_nonneg (mul_nonneg (sq_nonneg _) (le_max_right _ _))
    (mul_nonneg (by norm_num) h.knot.1.le))

theorem Valid.d_nonneg (h : B.Valid) : 0 ≤ B.d :=
  mul_nonneg h.k_nonneg h.tilt_nonneg

namespace Applies

variable (h : Applies s B i)

include h

theorem length : 1 - own s i B.z ≤ B.U := by
  have hz := h.knot.1.le
  have hl := past_length s i hz
  have hm := mul_le_mul_of_nonneg_left
    (h.bounds.1.trans (le_add_of_nonneg_right (excess_nonneg s i B.z)))
    (hz.trans (coord_le_own s i hz))
  have hp : 0 < 1 - B.k / 2 := by
    unfold k
    linarith only [h.bounds.1, h.bounds.2, h.mass_hi]
  refine le_trans (sub_le_sub le_rfl ((div_le_iff₀ hp).mpr ?_)) (le_max_left _ _)
  unfold k
  linarith only [hl, hm]

omit h in
theorem part_eq :
    s.part (timeAt s B.z) i = rate I s.x i (timeAt s B.z) * own s i B.z := by
  unfold Schedule.part own
  ring

theorem remaining :
    excess s i B.z ≤ B.hi * B.U := by
  have hz := h.knot.1.le
  have hm := mul_le_mul_of_nonneg_right (s.bid_le_rate (timeAt s B.z) i)
    (hz.trans (coord_le_own s i hz))
  have hl := mul_le_mul_of_nonneg_left h.length h.active.le
  have hb := mul_le_mul_of_nonneg_right h.bounds.2 (le_max_right (1 - B.z / (1 - B.k / 2)) 0)
  change s.bid (timeAt s B.z) i * B.U ≤ B.hi * B.U at hb
  rw [excess_eq, part_eq (B := B)]
  linarith only [hm, hl, hb]

theorem rival : B.e ≤ rivalMass s i B.z := by
  have he := h.trial
  rw [residual_split s i] at he
  exact max_le (by linarith only [he, h.remaining])
    (sum_nonneg fun j _ ↦ excess_nonneg s j B.z)

theorem correction : alive s i B.z * corrected s i (timeAt s B.z) ≤ B.R := by
  have hl := (rival_bounds s i h.knot.1 h.knot.2).1
  have hp := (div_le_div_of_nonneg_right h.rival (sub_nonneg.mpr h.knot.2.le)).trans hl
  have hm := mul_le_mul_of_nonneg_left hp h.knot.1.le
  refine (corrected_bound s i h.knot.1.le).trans ?_
  unfold R
  simp only [div_eq_mul_inv, mul_inv_rev] at hm ⊢
  norm_num at hm ⊢
  linarith only [hm, h.trial]

theorem past {x : ℝ} (hx : s.part (timeAt s B.z) i = s.bid (timeAt s B.z) i * x) :
    B.z * rate I s.x i (timeAt s B.z) / s.bid (timeAt s B.z) i / alive s i B.z ≤
      B.b * x + B.c :=
  past_tangent s i h.knot.1.le h.toValid.k_nonneg
    (mul_le_mul_of_nonneg_left h.bounds.1 (by norm_num)) hx h.active h.correction B.t

theorem triangle_bound :
    1 - 720 / 1000 * triangle s i B.z B.U B.q ≤
      B.r + 720 / 1000 * excess s i B.z * B.tilt := by
  have he := h.trial
  rw [residual_split s i] at he
  have hy := (rival_bounds s i h.knot.1 h.knot.2).2
  have ht := h.trial
  have hu : pressure s i (timeAt s B.z) ≤ (1 - B.a - B.lo + excess s i B.z) / B.z := by
    refine hy.trans (div_le_div_of_nonneg_right ?_ h.knot.1.le)
    rw [excess_eq]
    linarith only [ht, h.bounds.1]
  have hm := mul_le_mul_of_nonneg_left hu
    (mul_nonneg (sq_nonneg B.q) (show 0 ≤ B.U from le_max_right _ _))
  have hl := mul_le_mul_of_nonneg_left he h.fraction.1
  unfold triangle r tilt
  simp only [div_eq_mul_inv, mul_inv_rev] at hm ⊢
  norm_num at hm ⊢
  linarith only [hm, hl]

theorem share_mem {x : ℝ} (hx : s.part (timeAt s B.z) i = s.bid (timeAt s B.z) i * x) :
    x ∈ Icc (0 : ℝ) 1 := by
  have ht := timeAt_nonneg s B.z
  have hp := h.active
  exact ⟨nonneg_of_mul_nonneg_right (hx ▸ s.part_nonneg i ht) hp,
    le_of_mul_le_mul_left (by rw [← hx, mul_one]; exact s.part_le_bid (by norm_num) i ht) hp⟩

theorem future {x : ℝ} (hx : s.part (timeAt s B.z) i = s.bid (timeAt s B.z) i * x) :
    alive s i B.z ≤ B.cap x := by
  have hl := sub_nonneg.mpr (h.share_mem hx).2
  have hcap := add_pos_of_pos_of_nonneg h.pos (mul_nonneg h.toValid.d_nonneg hl)
  have hs := sub_nonneg.mpr (alive_le_one s i B.z)
  have hy := (future_survival s i h.knot.1.le h.length h.toValid.fraction).trans
    (mul_le_mul_of_nonneg_left h.triangle_bound hs)
  let m := 720 / 1000 * excess s i B.z
  let l := B.k * (1 - x)
  have hml : l ≤ m := by
    have hh := mul_le_mul_of_nonneg_right h.bounds.1 hl
    unfold l m k
    rw [excess_eq, hx]
    linarith only [hh]
  have hden := add_pos_of_pos_of_nonneg h.pos (mul_nonneg
    (show 0 ≤ m from mul_nonneg (by norm_num) (excess_nonneg s i _)) h.toValid.tilt_nonneg)
  change m ≤ (1 - alive s i B.z) * (B.r + m * B.tilt) at hy
  rw [cap, le_sub_comm, div_le_iff₀ hcap]
  apply le_of_mul_le_mul_right _ hden
  have he : B.r + B.d * (1 - x) = B.r + l * B.tilt := by unfold d l; ring
  rw [he]
  change l * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_right hml h.pos.le,
    mul_le_mul_of_nonneg_right hy (he ▸ hcap.le : 0 ≤ B.r + l * B.tilt)]

/-- The label's normalized active rate lies below the comparison curve. -/
theorem curve_bound {x : ℝ} (hx : s.part (timeAt s B.z) i = s.bid (timeAt s B.z) i * x) :
    B.z * rate I s.x i (timeAt s B.z) / s.bid (timeAt s B.z) i ≤ B.curve x := by
  have ht := (div_le_iff₀ (alive_pos s i B.z)).mp (h.past hx)
  exact ht.trans (mul_le_mul_of_nonneg_left (h.future hx)
    (add_nonneg (mul_nonneg h.slope.1.le (h.share_mem hx).1) h.offset) |>.trans_eq (mul_comm _ _))

end Applies

end Bin

end ProphetSeparation.Calibration

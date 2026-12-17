module

public import ProphetSeparation.Calibration.SingleStage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coordinates for a coalesced price

Use the crossing L and prior mass p as free parameters. The
resulting score and its moments can be evaluated without solving a
root equation. They also make sense at corners whose score exceeds one.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration


open Set

open intervalIntegral

/-- A coalesced arc specified by the drift, prior probability and terminal coordinate. -/
structure Slice where
  D : Drift
  p : ℝ
  L : ℝ

namespace Slice

/-- Initial survival. -/
def a (s : Slice) := 1 - s.p * s.D.T s.L

/-- Conditions needed for a finite grid evaluation. -/
structure Valid (s : Slice) : Prop where
  prob : s.p ∈ Icc (0 : ℝ) 1
  time : s.L ∈ Ioc (0 : ℝ) 1
  pos : 0 < s.a

/-- Reciprocal survival. -/
def h (s : Slice) (z : ℝ) := (s.D.level s.p s.a z)⁻¹

/-- Distance to the crossing in the time primitive. -/
def lag (s : Slice) (z : ℝ) := s.D.T s.L - s.D.T z

/-- Tail of a price weight. -/
def tail (s : Slice) (C : ℝ → ℝ) (z : ℝ) := areaTo C s.L - areaTo C z

/-- Score at the crossing. -/
def w (s : Slice) := areaTo s.h s.L

/-- The rank where this score is being filled. -/
def rank (s : Slice) := (1 - s.p) * s.w

/-- Second moment through the crossing. -/
def J (s : Slice) := areaTo (fun z ↦ s.h z ^ 2) s.L

/-- Third moment through the crossing. -/
def K (s : Slice) := areaTo (fun z ↦ s.h z ^ 3) s.L

/-- Weighted second moment. -/
def M (s : Slice) (C : ℝ → ℝ) := areaTo (fun z ↦ s.h z ^ 2 * s.tail C z) s.L

/-- Weighted third moment. -/
def N (s : Slice) (C : ℝ → ℝ) := areaTo (fun z ↦ s.h z ^ 3 * s.tail C z) s.L

/-- Slope at the crossing. -/
def c (s : Slice) := s.p * s.D.G s.L

/-- Coefficient of the weighted second moment at endpoint parameter v. -/
def beta (s : Slice) (v : ℝ) := (1 / s.w + v) / (1 + v * s.J)

/-- The rank charge with an arbitrary endpoint parameter. -/
def price (s : Slice) (C : ℝ → ℝ) (v : ℝ) :=
  areaTo C s.L - s.beta v * s.M C

/-- Unit-rank charge with the true endpoint for this slice. -/
def Q (s : Slice) (C : ℝ → ℝ) := s.price C s.c

/-- The slice giving a specified score. -/
def atScore (D : Drift) (p w : ℝ) : Slice := ⟨D, p, D.stop p 1 w⟩

variable {s : Slice} {x v : ℝ} {C : ℝ → ℝ}

theorem atScore_a (D : Drift) {p w : ℝ} (hp : 0 ≤ p) (hw : 0 ≤ w) :
    (atScore D p w).a = D.start p 1 w := (D.start_eq hp zero_lt_one hw).symm

theorem atScore_valid (D : Drift) {p w : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hw : w ∈ Ioc (0 : ℝ) 1) :
    (atScore D p w).Valid := by
  refine ⟨hp, ⟨D.stop_pos hp.1 zero_lt_one hw.1, ?_⟩, ?_⟩
  · exact (D.stop_le hp.1 ⟨zero_lt_one, le_rfl⟩ hw.1).trans hw.2
  rw [atScore_a D hp.1 hw.1.le]
  exact D.start_pos hp.1 zero_lt_one hw.1.le

theorem atScore_w (D : Drift) {p w : ℝ} (hp : 0 ≤ p) (hw : 0 ≤ w) :
    (atScore D p w).w = w := by
  unfold Slice.w h
  rw [atScore_a D hp hw]
  exact D.run_stop hp zero_lt_one hw

theorem level_eq (s : Slice) (x : ℝ) : s.D.level s.p s.a x = 1 - s.p * s.lag x := by
  unfold Drift.level a lag
  ring

theorem h_eq (s : Slice) (x : ℝ) : s.h x = (1 - s.p * s.lag x)⁻¹ := by
  rw [h, level_eq]

theorem h_end (s : Slice) : s.h s.L = 1 := by simp [h_eq, lag]

theorem tail_cont (s : Slice) (hc : Continuous C) : Continuous (s.tail C) :=
  continuous_const.sub (areaTo_cont hc)

theorem tail_nonneg (hc : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ C x)
    (hC : Continuous C) (hl : s.L ≤ 1) (hx : x ∈ Icc (0 : ℝ) s.L) : 0 ≤ s.tail C x := by
  rw [tail, areaTo_sub hC]
  exact integral_nonneg hx.2 fun _ ht ↦ hc _ (Icc_subset_Icc hx.1 hl ht)

namespace Valid

variable (H : s.Valid)
include H

theorem h_cont : Continuous s.h := s.D.inv_cont H.prob.1 H.pos

theorem h_pos (z : ℝ) : 0 < s.h z := inv_pos.mpr (s.D.level_pos H.prob.1 H.pos z)

theorem h_anti : Antitone s.h :=
  fun z _ hz ↦ inv_anti₀ (s.D.level_pos H.prob.1 H.pos z) (s.D.level_mono H.prob.1 _ hz)

theorem one_le (hx : x ≤ s.L) : 1 ≤ s.h x :=
  s.h_end.symm.trans_le (H.h_anti hx)

theorem c_nonneg : 0 ≤ s.c := mul_nonneg H.prob.1 (s.D.bounds _ H.time.1.le).1

theorem L_le_w : s.L ≤ s.w := by
  have he : (∫ _ in (0 : ℝ)..s.L, (1 : ℝ)) ≤ s.w :=
    integral_mono_on H.time.1.le intervalIntegrable_const (H.h_cont.intervalIntegrable _ _)
      fun _ hx ↦ H.one_le hx.2
  simpa using he

theorem w_pos : 0 < s.w := H.time.1.trans_le H.L_le_w

theorem w_le_J : s.w ≤ s.J := by
  apply integral_mono_on H.time.1.le (H.h_cont.intervalIntegrable _ _)
    ((H.h_cont.pow 2).intervalIntegrable _ _)
  intro z hz
  exact le_self_pow₀ (H.one_le hz.2) (by decide)

theorem J_pos : 0 < s.J := H.w_pos.trans_le H.w_le_J

theorem beta_pos (hv : 0 ≤ v) : 0 < s.beta v := by
  have := H.w_pos
  have := H.J_pos
  unfold beta
  positivity

theorem beta_anti : AntitoneOn s.beta (Ici 0) := by
  intro x hx y hy hxy
  have hw := H.w_pos
  have hj := H.J_pos
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  unfold beta
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr H.w_le_J)]

theorem M_nonneg (hC : Continuous C) (hc : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ C x) :
    0 ≤ s.M C :=
  integral_nonneg H.time.1.le fun _ hx ↦
    mul_nonneg (sq_nonneg _) (tail_nonneg hc hC H.time.2 hx)

theorem price_mono (hC : Continuous C) (hc : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ C x) :
    MonotoneOn (s.price C) (Ici 0) :=
  fun _ hx _ hy hxy ↦ sub_le_sub_left
    (mul_le_mul_of_nonneg_right (H.beta_anti hx hy hxy) (H.M_nonneg hC hc)) _

end Valid

theorem Valid.M_eq (H : s.Valid) (hc : Continuous C) :
    s.M C = ∫ z in (0 : ℝ)..s.L, C z * s.D.J s.p s.a z := by
  have he := areaTo_exchange hc (g := fun z ↦ s.h z ^ 2) (H.h_cont.pow 2) s.L
  refine Eq.trans ?_ he.symm
  apply integral_congr
  intro z _
  exact mul_comm _ _

theorem quote_eq (D : Drift) {p w : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hw : w ∈ Ioc (0 : ℝ) 1) (hc : Continuous C) :
    D.quote C p w = (atScore D p w).Q C := by
  let s := atScore D p w
  have ha : s.a = D.start p 1 w := atScore_a D hp.1 hw.1.le
  have he : s.w = w := atScore_w D hp.1 hw.1.le
  have ht : D.terminal p s.a w = 1 := by
    rw [ha, D.terminal_start hp.1 zero_lt_one hw.1.le]
  have hm : D.meet p s.a w = s.L := by rw [ha]; rfl
  have hv := atScore_valid D hp hw
  change D.quote C p w = s.Q C
  rw [Drift.quote, ← ha, Drift.marginal, Drift.factor, Drift.hazard, ht, hm,
    Q, price, beta, he, Valid.M_eq hv hc]
  change (w * areaTo C s.L - (1 * (1 + s.c * w) / (1 + s.c * 1 * s.J)) *
    (∫ z in (0 : ℝ)..s.L, C z * s.D.J s.p s.a z)) / w = _
  have := hw.1
  have h₀ : 0 ≤ s.c := hv.c_nonneg
  have h₁ : 0 < s.J := hv.J_pos
  field_simp
  ring

end ProphetSeparation.Calibration.Slice

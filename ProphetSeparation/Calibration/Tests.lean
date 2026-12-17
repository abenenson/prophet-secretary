module

public import ProphetSeparation.Calibration.CornerPrice
public import ProphetSeparation.Calibration.RateTest
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interpreting the scalar fee tests

Split the Boolean certificate into individual endpoint bounds. The
state also records the geometry and the coupling of the two clocks.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Grid

open Set

open intervalIntegral

open Box Slice

/-- All successful endpoint tests for a single rectangle. -/
structure Checked (a : Calc) (v : Rates) : Prop where
  lowOK : (a.s.p * floorSpeed).ok = true
  low_nn : 0 ≤ a.low
  cOK : a.s.c.ok = true
  cl_nn : 0 ≤ a.cl
  delayOK : a.delay.ok = true
  massOK : (a.s.p * missing).ok = true
  rhoOK : (a.s.c * point a.S).ok = true
  r_lt : a.r < (scale : Int)
  highOK : a.h.ok = true
  productOK : (point a.r * a.h).ok = true
  product_lt : (point a.r * a.h).hi < (scale : Int)
  wOK : a.s.w.ok = true
  squareOK : a.square.ok = true
  devOK : a.deviation.ok = true
  gapOK : a.gapTest.ok = true
  creditOK : a.credit.ok = true
  u_nn : 0 ≤ a.u
  cubicOK : a.cubic.ok = true
  capOK : a.cap.ok = true
  resultOK : a.result.ok = true
  centeredOK : a.centered.ok = true
  E_ge : max a.offset 0 ≤ a.E
  boundOK : a.bound.ok = true
  bound_le : a.bound.hi ≤ (v.bound : Int)
  negOK : (a.s.p * point a.offset).ok = true
  neg_le : (v.plus : Int) - v.minus ≤ (a.s.p * point a.offset).lo
  subOK : (2 * a.s.p * point a.u).ok = true
  sub_le : (v.deduction : Int) ≤ (2 * a.s.p * point a.u).lo
  twiceOK : (2 * a.s.p).ok = true
  twice_le : (2 * a.s.p).hi ≤ (v.twice : Int)
  excessOK : (a.e.core.J - a.e.core.w).ok = true
  tailOK : a.tail.ok = true
  tail_le : a.tail.hi ≤ (v.tail : Int)
  invOK : Calc.inv.ok = true
  inv_le : Calc.inv.hi ≤ (v.inv : Int)
  stop_le : a.stop ≤ (v.stop : Int)

/-- Nominal and actual crossings and the checked rectangle containing the first. -/
structure State (a : Calc) (v : Rates) (s t : Slice) : Prop extends Checked a v where
  sw : a.d.Ready
  ne : a.e.Ready
  left : Pair a.d.arc s
  right : Pair s a.e.arc
  move : Shift s t

variable {a : Calc} {v : Rates} {s t : Slice}

theorem checked (h : a.check v = true) : Checked a v := by
  simp only [Calc.check, Calc.timeOK, Calc.momentsOK, Calc.linearOK, Calc.ratesOK,
    Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  exact ⟨h0.1.1.1.1.1.1.1.1.1.1,
    h0.1.1.1.1.1.1.1.1.1.2,
    h0.1.1.1.1.1.1.1.1.2,
    h0.1.1.1.1.1.1.1.2,
    h0.1.1.1.1.1.1.2,
    h0.1.1.1.1.1.2,
    h0.1.1.1.1.2,
    h0.1.1.1.2,
    h0.1.1.2,
    h0.1.2,
    h0.2,
    h1.1.1.1.1.1.1,
    h1.1.1.1.1.1.2,
    h1.1.1.1.1.2,
    h1.1.1.1.2,
    h1.1.1.2,
    h1.1.2,
    h1.2,
    h2.1.1.1,
    h2.1.1.2,
    h2.1.2,
    h2.2,
    h3.1.1.1.1.1.1.1.1.1.1.1.1.1,
    h3.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h3.1.1.1.1.1.1.1.1.1.1.1.2,
    h3.1.1.1.1.1.1.1.1.1.1.2,
    h3.1.1.1.1.1.1.1.1.1.2,
    h3.1.1.1.1.1.1.1.1.2,
    h3.1.1.1.1.1.1.1.2,
    h3.1.1.1.1.1.1.2,
    h3.1.1.1.1.1.2,
    h3.1.1.1.1.2,
    h3.1.1.1.2,
    h3.1.1.2,
    h3.1.2,
    h3.2⟩

theorem value_zero : value 0 = 0 := by simp [value]

theorem value_nonneg {n : ℤ} (hn : 0 ≤ n) : 0 ≤ value n := value_zero.symm.trans_le (value_mono hn)

theorem value_lt_one {n : ℤ} (hn : n < (scale : ℤ)) : value n < 1 := by
  have h : (n : ℝ) < scale := by exact_mod_cast hn
  exact (div_lt_one scale_pos).mpr h

theorem speed_fit : floorSpeed.Fits (720 / 1000) := by
  rw [show (720 / 1000 : ℝ) = value 720000000000 by norm_num [value, scale]]
  exact point_fits _

theorem missing_fit : missing.Fits budget := by
  rw [show budget = value 22158113379 by norm_num [budget, value, scale]]
  exact point_fits _

theorem half_fit : Calc.half.Fits (1 / 2) := by
  rw [show (1 / 2 : ℝ) = value 500000000000 by norm_num [value, scale]]
  exact point_fits _

theorem Vertex.length_value (d : Vertex) : value d.lengthCode = d.arc.L := by
  change value d.lengthCode = mark d.z
  norm_num [lengthCode, value, scale, mark]
  ring

namespace State

variable (H : State a v s t)
include H

theorem core : Bounds a.s s.data := rectangle_bounds H.sw H.ne H.left H.right

theorem length_fit : a.L.Fits s.L := by
  have hd := point_fits a.d.lengthCode
  have he := point_fits a.e.lengthCode
  rw [Vertex.length_value] at hd he
  exact hd.hull he H.left.time H.right.time

theorem low : value a.low ≤ s.p * (720 / 1000) :=
  (H.core.p.mul speed_fit H.lowOK).1

theorem cl : value a.cl ≤ s.c := (H.core.c H.cOK).1

end State

end ProphetSeparation.Calibration.Grid

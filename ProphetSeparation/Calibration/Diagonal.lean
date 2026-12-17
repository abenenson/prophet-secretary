module

public import ProphetSeparation.Calibration.FormulaBounds
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Propagation from opposite corners

The moments increase with the prior and crossing length. The
nominal speed and tariff decrease in the crossing length.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Grid

open Set

open intervalIntegral

open Box Slice

variable {v d e : Vertex} {s : Slice} {i : ℕ}

theorem tariff_fits (hi : i ≤ 256) : (tariffBox i).Fits (costCurve (loc i)) :=
  span_fits (node_values hi).2.1

namespace Vertex.Ready

variable (H : v.Ready)
include H

theorem core : Bounds v.core v.arc.data := by
  have hu := (node_values H.index).1
  have hc := (node_values H.index).2.1
  rw [loc_mark] at hu hc
  exact ⟨nat_fits v.p, span_fits hu, span_fits hc,
    span_fits (H.moment .w), span_fits (H.moment .j), span_fits (H.moment .k),
    span_fits (H.moment .m), span_fits (H.moment .n), span_fits (H.moment .k4),
    span_fits (H.moment .n4)⟩

theorem time_fit : v.time.Fits (v.arc.D.T v.arc.L) := by
  have ht := (node_values H.index).2.2.1
  rw [loc_mark] at ht
  exact span_fits ht

theorem total_fit : v.totalCost.Fits (areaTo costCurve v.arc.L) := by
  have ht := (node_values H.index).2.2.2
  rw [loc_mark] at ht
  exact span_fits ht

theorem charge_fit : v.charge.Fits (v.arc.Q costCurve) := by
  rw [Q, price, beta, div_mul_eq_mul_div]
  exact H.total_fit.sub ((H.core.A.mul H.core.M).div H.core.B)

theorem rank_fit : v.rank.Fits v.arc.rank :=
  (one_box.sub H.core.p).mul H.core.w

end Vertex.Ready

theorem speed_falls {s t : Slice} (H : Pair s t) : t.D.G t.L ≤ s.D.G s.L := by
  rw [H.drift]
  exact t.D.anti H.left.time.1.le H.right.time.1.le H.time

theorem reversed_hull {a b : Box} {x y z : ℝ} (ha : a.Fits x) (hb : b.Fits y)
    (hl : y ≤ z) (hu : z ≤ x) : (a.hull b).Fits z := by
  intro h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨(value_mono (min_le_right _ _)).trans ((hb h₂).1.trans hl),
    hu.trans ((ha h₁).2.trans (value_mono (le_max_left _ _)))⟩

theorem rectangle_bounds (D : d.Ready) (E : e.Ready) (L : Pair d.arc s) (R : Pair s e.arc) :
    Bounds (rectangle d.core e.core) s.data := by
  have a := D.core
  have b := E.core
  have hu := reversed_hull a.U b.U (speed_falls R) (speed_falls L)
  have hc := reversed_hull a.C b.C (cost_anti R.time) (cost_anti L.time)
  exact ⟨a.p.hull b.p L.prob R.prob, hu, hc,
    a.w.hull b.w L.w_le R.w_le, a.J.hull b.J L.J_le R.J_le, a.K.hull b.K L.K_le R.K_le,
    a.M.hull b.M L.M_le R.M_le, a.N.hull b.N L.N_le R.N_le,
    a.K4.hull b.K4 L.fourth_le R.fourth_le, a.N4.hull b.N4 L.fourthCost_le R.fourthCost_le⟩

theorem corner_bound {q : Corner} {err : ℕ} (H : v.Ready) (h : q.test v err = true) :
    val q.rank ≤ v.arc.rank ∧ v.arc.Q costCurve + val err ≤ val q.charge := by
  simp only [Corner.test, Bool.and_eq_true, decide_eq_true_eq] at h
  have hr := (value_mono h.1.2).trans (H.rank_fit h.1.1.1).1
  have hq := value_mono h.2
  rw [value_add, value_nat, value_nat] at hq
  rw [value_nat] at hr
  exact ⟨hr, (add_le_add (H.charge_fit h.1.1.2).2 le_rfl).trans hq⟩

end ProphetSeparation.Calibration.Grid

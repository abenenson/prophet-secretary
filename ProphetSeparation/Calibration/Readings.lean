module

public import ProphetSeparation.Calibration.Channel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interpreting the moment samples

A checked vertex specifies a crossing and a prior probability. Its
denominator bound works at every earlier sample, including the last
midpoint. All primitive bounds refer to the same nominal curves.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Grid.Vertex

open Set

open intervalIntegral Slice

/-- The nominal crossing represented by a vertex. -/
def arc (v : Vertex) : Slice := ⟨nominal, val v.p, mark v.z⟩

/-- Grid location and kernel evidence for one vertex. -/
structure Ready (v : Vertex) : Prop where
  length : v.z ∈ Ioc 0 128
  prob : v.p ≤ scale
  checked : v.valid primitives = true

variable {v : Vertex} {i : ℕ}

namespace Ready

variable (H : v.Ready)
include H

theorem index : 2 * v.z ≤ 256 := by have := H.length.2; omega

theorem safe : v.p * digit 48 primitives.tHi (2 * v.z) < scale * scale := by
  have h := H.checked
  simp only [Vertex.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1

theorem lower_safe : v.p * digit 48 primitives.tLo (2 * v.z) < scale * scale := by
  have he := (node_values H.index).2.2.1
  have hl := (div_le_div_iff_of_pos_right scale_pos).mp (he.1.trans he.2)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.cast_le.mp hl)) H.safe

theorem valid : v.arc.Valid := by
  have ht := (node_values H.index).2.2.1.2
  rw [loc_mark] at ht
  have hz := H.length.1
  have he : mark 128 = 1 := by norm_num [mark]
  exact ⟨⟨val_nonneg _, (val_mono H.prob).trans_eq val_scale⟩,
    ⟨by change 0 < mark v.z; unfold mark; positivity, (mark_mono H.length.2).trans_eq he⟩,
    (den_pos H.safe).trans_le
      (sub_le_sub_left (mul_le_mul_of_nonneg_left ht (val_nonneg v.p)) _)⟩

theorem at_lower (a : Channel) (hi : i < v.z) :
    val (a.read (primitives.lo v.z v.p i)) ≤ a.integrand v.arc (loc (2*i+1)) := by
  have hz := H.index
  have hL : loc (2*i+1) ≤ mark v.z := by rw [← loc_mark]; exact loc_mono (by omega)
  have hv := (node_values H.index).2.2
  rw [loc_mark] at hv
  have hx := (node_values (show 2*i+1 ≤ 256 by omega)).2.2
  unfold Primitives.lo Channel.integrand
  apply a.sample_lower
  · have hs := lt_of_le_of_lt (Nat.mul_le_mul_left v.p
      (Nat.sub_le (digit 48 primitives.tLo (2*v.z)) (digit 48 primitives.tHi (2*i+1))))
      H.lower_safe
    refine (reciprocal_down hs).trans ?_
    rw [h_eq]
    have hp : 0 < 1 - v.arc.p * v.arc.lag (loc (2*i+1)) := by
      rw [← level_eq]
      exact v.arc.D.level_pos H.valid.prob.1 H.valid.pos _
    exact inv_anti₀ hp (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (sub_lower hv.1.1 hx.1.2 (nominal.T_mono hL)) (val_nonneg _)) _)
  exact sub_lower hv.2.1 hx.2.2 (sub_nonneg.mp (cost_tail_pos (s := v.arc) hL))

theorem at_upper (a : Channel) (hi : i ≤ v.z) :
    a.integrand v.arc (mark i) ≤ val (a.read (primitives.hi v.z v.p i)) := by
  have hz := H.index
  have hv := (node_values H.index).2.2
  have hx := (node_values (show 2*i ≤ 256 by omega)).2.2
  rw [loc_mark] at hv hx
  unfold Primitives.hi Channel.integrand
  apply a.sample_upper
  · have hs := lt_of_le_of_lt (Nat.mul_le_mul_left v.p
      (Nat.sub_le (digit 48 primitives.tHi (2*v.z)) (digit 48 primitives.tLo (2*i))))
      H.safe
    refine le_trans ?_ (reciprocal_up hs)
    rw [h_eq]
    exact inv_anti₀ (den_pos hs) (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (sub_upper hv.1.2 hx.1.1) (val_nonneg _)) _)
  · exact sub_upper hv.2.2 hx.2.1
  · exact (H.valid.h_pos _).le
  · exact cost_tail_pos (mark_mono hi)

end Ready

end ProphetSeparation.Calibration.Grid.Vertex

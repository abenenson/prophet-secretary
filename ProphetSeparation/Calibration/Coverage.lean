module

public import ProphetSeparation.Calibration.Location
public import ProphetSeparation.Calibration.Tiled
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coverage of the two-dimensional grid

Given a time slab, walk along the cells to the chosen prior index.
Stopping before that index contradicts the score bound. The short
initial interval uses its own analytic estimate.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Grid

open Set

open intervalIntegral

open Slice

variable {s t : Slice} {i j r : ℕ}

theorem walk {as : List Cell} {ds es : List Vertex}
    (hi : i ∈ Ioo 0 64) (hj : j < 64) (hs : s.D = nominal)
    (ht : Shift s t) (hw : s.w ≤ 1) (hL : s.L ∈ Icc (edge i) (edge (i+1)))
    (hm : s.p ∈ Icc (edge j) (edge (j+1))) (hr : r ≤ j)
    (hc : tiles i r as ds es = true) (ha : as.all (fun x ↦ x.all 0 columns) = true)
    (hd : ds.all (fun x ↦ x.valid primitives) = true)
    (he : es.all (fun x ↦ x.valid primitives) = true) :
    s.Rated t costCurve ratio prices := by
  induction as generalizing r ds es with
  | nil =>
    cases ds with
    | nil => simp [tiles] at hc
    | cons d ds =>
      have hn : r ≠ 64 := (hr.trans_lt hj).ne
      simp only [tiles, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [List.all_cons, Bool.and_eq_true] at hd
      have hv := hc.resolve_left hn
      have D := located ⟨hi.1, hi.2.le⟩ (hr.trans hj.le) hv.1 hd.1
      exact (excluded D hv.2 hs ht.nom hw hL.1 ((edge_mono hr).trans hm.1)).elim
  | cons a as ih =>
    rcases ds with _ | ⟨d, _ | ⟨b, ds⟩⟩ <;> try solve | simp [tiles] at hc
    rcases es with _ | ⟨c, _ | ⟨e, es⟩⟩ <;> try solve | simp [tiles] at hc
    simp only [tiles, Bool.and_eq_true] at hc
    rw [List.all_cons, Bool.and_eq_true] at ha hd he
    rcases hr.eq_or_lt with h | h
    · subst r
      have hu := hd.2
      have hv := he.2
      rw [List.all_cons, Bool.and_eq_true] at hu hv
      exact retained hi hc.1 ha.1 hd.1 hv.1 hu.1 he.1 hs ht hL hm
    exact ih h hc.2 ha.2 hd.2 he.2

theorem consecutive_mem {n : ℕ} (h : Consecutive i n) (hl : i ≤ j) (hu : j < i + n) :
    Evidence j := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [Consecutive] at h
    rcases hl.eq_or_lt with rfl | hl
    · exact h.1
    exact ih h.2 hl (by omega)

/-- The checked menu, including every deficit column. -/
theorem menu : Menu nominal costCurve ratio prices := by
  refine ⟨prices_short, ?_⟩
  intro s t hs ht hw hl
  have hL : s.L ∈ Icc (edge 0) (edge 64) := by
    norm_num [edge]
    exact ⟨ht.nom.time.1.le, ht.nom.time.2⟩
  have hp : s.p ∈ Icc (edge 0) (edge 64) := by
    norm_num [edge]
    exact ht.nom.prob
  obtain ⟨i, hi, h₁⟩ := grid_case (by decide : 0 < 64) hL
  obtain ⟨j, hj, h₂⟩ := grid_case (by decide : 0 < 64) hp
  have hlo : 2 ≤ i := by
    by_contra! he
    have hh := h₁.2.trans (edge_mono (show i+1 ≤ 2 by omega))
    exact hl.not_ge (hh.trans_eq (by norm_num [edge]))
  obtain ⟨as, ds, es, hc, ha, hd, he⟩ := consecutive_mem all_slabs hlo (by omega)
  exact walk ⟨by omega, hi⟩ hj hs ht hw h₁ h₂ (Nat.zero_le _) hc ha hd he

end ProphetSeparation.Calibration.Grid

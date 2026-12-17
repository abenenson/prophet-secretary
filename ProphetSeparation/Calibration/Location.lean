module

public import ProphetSeparation.Calibration.Fee
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Location of a retained or excluded rectangle

A tested vertex has the required prior mass and crossing length.
An excluded vertex has score above one even at the lower corner.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Grid

open Set

open intervalIntegral

open Slice

/-- Common coordinate grid for crossing length and prior mass. -/
def edge (i : ℕ) : ℝ := i / 64

/-- A valid vertex placed at the intended two coordinates. -/
structure Located (d : Vertex) (i r : ℕ) : Prop extends d.Ready where
  z_eq : d.z = 2 * i
  time : d.arc.L = edge i
  prior : d.arc.p = edge r

variable {d e b c : Vertex} {s t : Slice} {i r : ℕ}

theorem edge_mono : Monotone edge :=
  fun _ _ h ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem located (hi : i ∈ Ioc 0 64) (hr : r ≤ 64)
    (hd : d.atNode i r = true) (hv : d.valid primitives = true) : Located d i r := by
  simp only [Vertex.atNode, Bool.and_eq_true, decide_eq_true_eq] at hd
  have hz : d.z ∈ Ioc 0 128 := by
    rw [hd.1]
    exact ⟨by have := hi.1; omega, by have := hi.2; omega⟩
  have hp : d.p ≤ scale := by rw [hd.2, scale]; omega
  refine ⟨⟨hz, hp, hv⟩, hd.1, ?_, ?_⟩
  · change mark d.z = _
    rw [hd.1]
    simp only [mark, edge, Nat.cast_mul, Nat.cast_ofNat]
    ring
  change val d.p = _
  rw [hd.2]
  norm_num [val, edge, scale]
  ring

theorem frame (hi : i < 64) (D : Located d i r) (E : Located e (i+1) (r+1))
    (B : Located b i (r+1)) (C : Located c (i+1) r) : Frame d e b c := by
  refine ⟨D.toReady, E.toReady, B.toReady, C.toReady, ⟨i, hi, D.z_eq, E.z_eq⟩, ?_, ?_, ?_⟩
  · rw [E.prior, D.prior]
    simp only [edge, Nat.cast_add, Nat.cast_one]
    ring
  · rw [E.prior, D.time, ← B.prior, ← B.time]
    rfl
  rw [D.prior, E.time, ← C.prior, ← C.time]
  rfl

theorem excluded (D : Located d i r) (h : scale < d.lower.w)
    (hs : s.D = nominal) (hv : s.Valid) (hw : s.w ≤ 1) (hl : edge i ≤ s.L)
    (hp : edge r ≤ s.p) : False := by
  have L : Pair d.arc s :=
    ⟨⟨hs.symm, D.prior.trans_le hp, D.time.trans_le hl⟩, D.valid, hv⟩
  have ht : val d.lower.w ≤ d.arc.w := (D.moment .w).1
  have hu := (ht.trans L.w_le).trans hw
  rw [← val_scale] at hu
  exact h.not_ge (Nat.cast_le.mp ((div_le_div_iff_of_pos_right scale_pos).mp hu))

theorem retained {a : Cell} (hi : i ∈ Ioo 0 64)
    (hv : a.tile i r d e b c = true) (hp : a.all 0 columns = true)
    (hd : d.valid primitives = true) (he : e.valid primitives = true)
    (hb : b.valid primitives = true) (hc : c.valid primitives = true)
    (hs : s.D = nominal) (ht : Shift s t) (hL : s.L ∈ Icc (edge i) (edge (i+1)))
    (hr : s.p ∈ Icc (edge r) (edge (r+1))) : s.Rated t costCurve ratio prices := by
  simp only [Cell.tile, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨hk, sw⟩, ne⟩, nw⟩, se⟩, hlink⟩, hcorners⟩, hcheck⟩ := hv
  have hx : i ∈ Ioc 0 64 := ⟨hi.1, hi.2.le⟩
  have hy : i+1 ∈ Ioc 0 64 := ⟨Nat.succ_pos i, hi.2⟩
  have D := located hx hk.le sw hd
  have E := located hy hk ne he
  have H := frame hi.2 D E (located hx hk nw hb) (located hy hk.le se hc)
  have L : Pair d.arc s :=
    ⟨⟨hs.symm, D.prior.trans_le hr.1, D.time.trans_le hL.1⟩, D.valid, ht.nom⟩
  have R : Pair s e.arc :=
    ⟨⟨hs, hr.2.trans_eq E.prior.symm, hL.2.trans_eq E.time.symm⟩, ht.nom, E.valid⟩
  exact paid H L R ht hlink hcorners hcheck hp

end ProphetSeparation.Calibration.Grid

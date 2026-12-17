module

public import ProphetSeparation.Calibration.Readings
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Midpoint and trapezoid sums on every initial panel sequence

The total for a full crossing and four prefix arrays for fee
deductions use the same inequality, with unrounded running sums.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Grid.Vertex

open Set

open intervalIntegral Slice

/-- Sum of lower samples through the boundary i, before division by 128. -/
def lows (v : Vertex) (a : Channel) (i : ℕ) :=
  total (fun j ↦ a.read (primitives.lo v.z v.p j)) i

/-- Sum of upper endpoint pairs through i, before division by 256. -/
def highs (v : Vertex) (a : Channel) (i : ℕ) :=
  total (fun j ↦ a.read (primitives.hi v.z v.p j) +
    a.read (primitives.hi v.z v.p (j+1))) i

/-- Integral along the represented crossing through panel boundary i. -/
def part (v : Vertex) (a : Channel) (i : ℕ) := areaTo (a.integrand v.arc) (mark i)

variable {v : Vertex} {i : ℕ}

namespace Ready

variable (H : v.Ready)
include H

theorem panel_bounds (a : Channel) (hi : i < v.z) :
    val (a.read (primitives.lo v.z v.p i)) / 128 ≤ v.part a (i+1) - v.part a i ∧
    v.part a (i+1) - v.part a i ≤
      (val (a.read (primitives.hi v.z v.p i)) +
        val (a.read (primitives.hi v.z v.p (i+1)))) / 256 := by
  have hf := a.cont H.valid
  have ha : 0 ≤ mark i := by unfold mark; positivity
  have hb : mark (i+1) ≤ v.arc.L := mark_mono hi
  have hm := mark_mono (Nat.le_succ i)
  have hc := (a.chord H.valid).restrict ha hb
  have hl := hc.midpoint hf hm
  have hu := hc.trapezoid hf hm
  have hd : mark (i+1) - mark i = 1 / 128 := by unfold mark; push_cast; ring
  have ht : (mark i + mark (i+1)) / 2 = loc (2*i+1) := by
    unfold loc mark
    push_cast
    ring
  rw [hd, ht, ← areaTo_sub hf] at hl
  rw [hd, ← areaTo_sub hf] at hu
  unfold part
  constructor
  · linarith only [hl, H.at_lower a hi]
  linarith only [hu, H.at_upper a hi.le, H.at_upper a hi]

theorem sums (a : Channel) (hi : i ≤ v.z) :
    val (v.lows a i) / 128 ≤ v.part a i ∧ v.part a i ≤ val (v.highs a i) / 256 := by
  induction i with
  | zero => simp [lows, highs, total, part, val, mark, areaTo_zero]
  | succ i ih =>
    obtain ⟨hl, hu⟩ := ih (by omega)
    have h := H.panel_bounds a hi
    unfold lows highs at *
    rw [total, total, val_add, val_add, val_add]
    constructor <;> linarith only [h.1, h.2, hl, hu]

theorem full_test (a : Channel) : v.encloses primitives a.read = true := by
  have h := H.checked
  simp only [Vertex.valid, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, hw⟩, hj⟩, hk⟩, hm⟩, hn⟩, hk₄⟩, hn₄⟩ := h
  cases a with
  | w => exact hw
  | j => exact hj
  | k => exact hk
  | m => exact hm
  | n => exact hn
  | k4 => exact hk₄
  | n4 => exact hn₄

theorem moment (a : Channel) :
    areaTo (a.integrand v.arc) v.arc.L ∈ Icc (val (a.read v.lower)) (val (a.read v.upper)) := by
  have ht := H.full_test a
  simp only [Vertex.encloses, Bool.and_eq_true, decide_eq_true_eq] at ht
  change a.read v.lower * 128 ≤ v.lows a v.z ∧ v.highs a v.z ≤ a.read v.upper * 256 at ht
  have hl := val_mono ht.1
  have hu := val_mono ht.2
  rw [show val (a.read v.lower * 128) = val (a.read v.lower) * 128 by
    unfold val; push_cast; ring] at hl
  rw [show val (a.read v.upper * 256) = val (a.read v.upper) * 256 by
    unfold val; push_cast; ring] at hu
  obtain ⟨ha, hb⟩ := H.sums a (i := v.z) le_rfl
  change v.part a v.z ∈ _
  constructor <;> linarith only [hl, hu, ha, hb]

omit H in
theorem run_eq {d : ℕ} {f : ℕ → ℕ} {n : ℕ}
    (hz : digit 64 d 0 = 0)
    (hs : ∀ i < n, digit 64 d (i+1) = digit 64 d i + f i)
    (hi : i ≤ n) : digit 64 d i = total f i := by
  induction i with
  | zero => exact hz
  | succ i ih => rw [hs i hi, ih (by omega), total, Nat.add_comm]

theorem prefixes (hi : i ≤ v.z) :
    digit 64 v.sums.jHigh i = v.highs .j i ∧ digit 64 v.sums.nHigh i = v.highs .n i ∧
    digit 64 v.sums.jLow i = v.lows .j i ∧ digit 64 v.sums.kLow i = v.lows .k i := by
  have h := H.checked
  simp only [Vertex.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h0⟩, hp⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  have hs := Shape.every_spec hp
  simp only [Vertex.panel, Bool.and_eq_true, decide_eq_true_eq] at hs
  unfold highs lows
  rw [show Channel.j.read = Moments.j from rfl, show Channel.n.read = Moments.n from rfl,
    show Channel.k.read = Moments.k from rfl]
  exact ⟨run_eq (by omega) (fun j hj ↦ (hs j hj).1.1.1) hi,
    run_eq (by omega) (fun j hj ↦ (hs j hj).1.1.2) hi,
    run_eq (by omega) (fun j hj ↦ (hs j hj).1.2) hi,
    run_eq (by omega) (fun j hj ↦ (hs j hj).2) hi⟩

omit H in
theorem up256 (x : ℕ) : val x / 256 ≤ val (up x 256) := by
  simpa only [Nat.cast_ofNat] using up_val x (show 0 < 256 by decide)

omit H in
theorem down128 (x : ℕ) : val (x / 128) ≤ val x / 128 := by
  simpa only [Nat.cast_ofNat] using down_val x (show 0 < 128 by decide)

theorem prefix_j_upper (hi : i ≤ v.z) :
    v.arc.j (mark i) ≤ val (up (digit 64 v.sums.jHigh i) 256) := by
  rw [(H.prefixes hi).1]
  exact (H.sums .j hi).2.trans (up256 (v.highs .j i))

theorem prefix_n_upper (hi : i ≤ v.z) :
    v.arc.m costCurve (mark i) ≤ val (up (digit 64 v.sums.nHigh i) 256) := by
  rw [(H.prefixes hi).2.1]
  exact (H.sums .n hi).2.trans (up256 (v.highs .n i))

theorem prefix_j_lower (hi : i ≤ v.z) :
    val (digit 64 v.sums.jLow i / 128) ≤ v.arc.j (mark i) := by
  rw [(H.prefixes hi).2.2.1]
  exact (down128 (v.lows .j i)).trans (H.sums .j hi).1

theorem prefix_k_lower (hi : i ≤ v.z) :
    val (digit 64 v.sums.kLow i / 128) ≤ v.arc.k (mark i) := by
  rw [(H.prefixes hi).2.2.2]
  exact (down128 (v.lows .k i)).trans (H.sums .k hi).1

end Ready

end ProphetSeparation.Calibration.Grid.Vertex

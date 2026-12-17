module

public import ProphetSeparation.WindowStrong.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Two histories for one retained offer

The price of an offer is evaluated on the other labels. Separating out
the distinguished label gives one history in which it has already been
rejected and another in which it is still pending.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WindowStrong

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ}


open Date Wait

/-- A retained type together with its seed and distinguished label. -/
structure Offer (n : ℕ) where
  I : Instance n
  d : ℝ
  w : Selector n
  μ : Mix (Rule n)
  a : Rule n
  F : ℝ
  j : Fin n
  m : ℝ
  i : Fin n
  x : ℝ
  tight : WaitTight I d margin
  credits : Credits I d w μ
  seed : Seed I d a F
  core : Core I w j m
  ne : j ≠ i
  lower : cutoff m ≤ choiceProb I w i x
  upper : choiceProb I w i x ≤ 0.97
  cheap : bill I d μ i x < 0.00000001

end ProphetSeparation.WindowStrong

namespace ProphetSeparation.WindowStrong.Offer

open Finset Date Wait
open Set (Icc Ico Ioo)
variable {n : ℕ}

variable (p : Offer n)

abbrev W := choiceProb p.I p.w p.i p.x
abbrev T := terminalDate p.F p.W
abbrev U := univ.erase p.i
abbrev O := p.U.erase p.j
abbrev D (t : ℝ) := gone p.I p.a p.j t
abbrev S (t : ℝ) := survive p.I p.a p.j t
abbrev Z (t : ℝ) := stock p.I p.a p.O t
abbrev A (t : ℝ) := live p.I p.d p.a p.U t
abbrev B (t : ℝ) := live p.I p.d p.a p.O t
abbrev P (t : ℝ) := price p.I p.d p.a p.O {p.j} t
abbrev extra (t : ℝ) := premium p.I p.d p.a p.O p.j t
abbrev lossAt (t : ℝ) := penalty p.I p.d p.a p.U p.i p.x t
abbrev fee := charge p.I p.d p.a p.i p.x

/-- Absent price margin, weighted by the other labels' survival. -/
def absent (t : ℝ) := p.Z t * (p.x-p.B t)

/-- Margin on the history where the distinguished label is gone. -/
def rejected (t : ℝ) := p.D t * p.absent t

/-- Margin on the history where the distinguished label remains. -/
def present (t : ℝ) := (1-t) * (p.Z t * (p.P t-p.x))

/-- A root of the mixed price, with the terminal date as a fallback. -/
structure Crossing (z : ℝ) : Prop where
  start : 0.017 ≤ z
  stop : z ≤ p.T
  above : p.x ≤ p.A z
  cases : p.A z = p.x ∨ z = p.T

variable {z t : ℝ}

theorem W_floor : 0.003 ≤ p.W := (cutoff_bounds p.m).1.trans p.lower

theorem W_pos : 0 < p.W := lt_of_lt_of_le (by norm_num) p.W_floor

theorem W_le : p.W ≤ 0.97 := p.upper

theorem W_unit : p.W ≤ 1 := (choiceProb_mem p.I p.w p.i p.x).2

theorem T_mem : p.T ∈ Ico (0.017:ℝ) 1 := terminal_mem p.seed p.W_pos p.W_unit

theorem insert_label : insert p.j p.O = p.U :=
  insert_erase (mem_erase.mpr ⟨p.ne, mem_univ _⟩)

theorem crossing : ∃ z, p.Crossing z := by
  have hs : p.x < p.A 0.017 := startup p.i p.x p.seed p.tight p.credits p.upper p.cheap
  rcases le_total p.x (p.A p.T) with h | h
  · exact ⟨p.T, p.T_mem.1, le_rfl, h, Or.inr rfl⟩
  have hc : ContinuousOn p.A (Icc 0.017 p.T) :=
    (live_cont p.I p.d p.a p.U).mono fun _ hu ↦
      ⟨le_trans (by norm_num) hu.1, hu.2.trans_lt p.T_mem.2⟩
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc' p.T_mem.1 hc
    (show p.x ∈ Set.Icc (p.A p.T) (p.A 0.017) from ⟨h, hs.le⟩)
  exact ⟨z, hz.1, hz.2, he.ge, Or.inl he⟩

theorem survival (t : ℝ) : p.S t = 1-t+p.D t := survive_eq p.I p.a p.j t

theorem mixture (ht : t ∈ Ico (0:ℝ) 1) :
    p.S t * p.A t = p.D t * p.B t + (1-t)*p.P t := by
  have hp : 0 < p.S t := survive_pos p.I p.a p.j ht
  have he := mean_insert p.I p.a (fun S ↦ val p.I p.d S (1-t)) (notMem_erase p.j p.U) ht
  rw [p.insert_label] at he
  have he' : p.A t = (1-(1-t)/p.S t)*p.B t + (1-t)/p.S t*p.P t := by
    simpa only [A, B, S, P, live, Wait.price, union_singleton, pending] using he
  rw [he']
  field_simp
  rw [p.survival]
  ring

theorem difference (ht : t ∈ Ico (0:ℝ) 1) :
    p.present t - p.rejected t = p.Z t * (p.S t * (p.A t-p.x)) := by
  unfold present rejected absent
  linarith only [congrArg (p.Z t * ·) (p.mixture ht),
    congrArg (fun y ↦ p.Z t * (y*p.x)) (p.survival t)]

theorem premium_eq (t : ℝ) :
    p.extra t = p.S t * p.absent t + (p.present t-p.rejected t) := by
  change (1-t) * p.Z t * (p.P t-p.B t) = _
  rw [p.survival, present, rejected, absent]
  ring

theorem two_sides (ht : t ∈ Ico (0:ℝ) 1) {y : ℝ}
    (ha : y ≤ p.rejected t) (hp : y ≤ p.present t) : y ≤ p.lossAt t := by
  have hf := fork p.I p.d p.a p.O p.i p.x (notMem_erase p.j p.U) ht
  rw [p.insert_label] at hf
  have hn := p.a.bounds p.i p.x t
  refine le_trans ?_ hf
  change y ≤ p.D t * (p.Z t * ((1-p.a.accept p.i p.x t)*(p.x-p.B t))) +
    (1-t) * (p.Z t * (p.a.accept p.i p.x t * (p.P t-p.x)))
  unfold present at hp
  unfold rejected absent at ha
  linarith only [mul_le_mul_of_nonneg_left hp hn.1,
    mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hn.2)]

variable {p}

theorem Crossing.mem (hz : p.Crossing z) : z ∈ Ico (0:ℝ) 1 :=
  ⟨le_trans (by norm_num) hz.start, hz.stop.trans_lt p.T_mem.2⟩

theorem Crossing.remains (hz : p.Crossing z) : 0.6*p.F*p.W ≤ 1-z := by
  have he := hz.stop
  unfold T terminalDate at he
  linarith only [he]

theorem Crossing.pending (hz : p.Crossing z) : p.rejected z ≤ p.present z := by
  rw [← sub_nonneg, p.difference hz.mem]
  exact mul_nonneg (Window.stock_pos p.I p.a p.O hz.mem).le
    (mul_nonneg (survive_pos p.I p.a p.j hz.mem).le (sub_nonneg.mpr hz.above))

theorem Crossing.root (hz : p.Crossing z) (ha : p.A z = p.x) :
    p.extra z = p.S z * p.absent z := by
  rw [p.premium_eq, p.difference hz.mem, ha, sub_self, mul_zero, mul_zero, add_zero]

end ProphetSeparation.WindowStrong.Offer

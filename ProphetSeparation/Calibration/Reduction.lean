module

public import ProphetSeparation.Calibration.Rated
public import ProphetSeparation.Calibration.Availability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a checked price schedule to an availability bound

The price schedule has two requirements, at short crossings and on
the retained rectangles. The shared column weights are constructed
only after fixing the true clock. The same weights pay every rank.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration


open Set

open Clock Slice

/-- Coverage on the short interval and on the mesh. -/
structure Menu (D : Drift) (C W : ℝ → ℝ) (P : ℕ → ℝ → ℝ) : Prop where
  short : ∀ r ∈ Icc (0 : ℝ) 1, ∀ i < 128, ∃ f : ℝ, 0 ≤ f ∧
    C 0 * (1 / 32 / (1 - D.T (1 / 32))) + budget * f ≤ P i r ∧
    ∀ z ∈ band i, base W z ≤ f
  mesh : ∀ s t : Slice, s.D = D → s.Shift t → s.w ≤ 1 → 1 / 32 < s.L → s.Rated t C W P

variable {D : Drift} {C W : ℝ → ℝ} {P : ℕ → ℝ → ℝ} {B : ℝ}
variable {n : ℕ} {I : Instance n} {hn : 0 < n} (s : Schedule I (priority hn) (720 / 1000))

theorem Plan.compare (H : Plan D C W) (ht : 1 ≤ ∫ z in (0 : ℝ)..1, speed s z)
    {p w : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hw : w ∈ Ioc (0 : ℝ) 1) :
    (atScore D p w).Shift (atScore (actual s) p w) := by
  refine ⟨atScore_valid _ hp hw, atScore_valid _ hp hw, rfl, ?_,
    fun z _ ↦ (speed_bounds s z).1, ?_, (H.savings s ht).cap⟩
  · rw [atScore_w _ hp.1 hw.1.le, atScore_w _ hp.1 hw.1.le]
  intro z hz
  change speed s z ≤ D.G z
  rw [H.match_speed z hz]
  exact speed_le_upper s hz

theorem Plan.cover (H : Plan D C W) (ht : 1 ≤ ∫ z in (0 : ℝ)..1, speed s z)
    (hm : Menu D C W P) (hb : Book P B) :
    Cover (actual s) (adjusted W (actual s)) (blend (missing D (actual s)) P)
      (areaTo (fun z ↦ base W z * missing D (actual s) z) 1) := by
  refine ⟨hb.continuous _, fun _ hr ↦ (H.savings s ht).blend_nonneg hb hr, ?_⟩
  intro p hp w hw _
  have hp' : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  let a := atScore D p w
  let b := atScore (actual s) p w
  have he : a.w = w := atScore_w _ hp'.1 hw.1.le
  have ha : a.Shift b := H.compare s ht hp' hw
  have hr : a.rank ∈ Icc (0 : ℝ) 1 := by
    rw [rank, he]
    change (1 - p) * w ∈ Icc (0 : ℝ) 1
    exact ⟨mul_nonneg (sub_nonneg.mpr hp'.2) hw.1.le,
      (mul_le_of_le_one_left hw.1.le (sub_le_self _ hp'.1)).trans hw.2⟩
  have hA := H.tariff.adjust (actual s)
  have hW : a.Weights b C W (adjusted W (actual s)) := by
    refine ⟨H.cont, H.anti, H.tariff.cont, H.tariff.nonneg, hA, ?_⟩
    intro z hz
    change C z - W z * (actual s).flow z = W z * (D.flow z - (actual s).flow z)
    rw [H.factor z hz, mul_sub]
  have hh : a.Settled b (adjusted W (actual s)) W P := by
    rcases le_or_gt a.L (1 / 32) with h | h
    · exact ha.settle_short hW h H.short (hm.short _ hr)
    exact ha.settle hW (hm.mesh a b rfl ha (he.trans_le hw.2) h)
  rw [quote_eq _ hp' hw hA.cont, ← show a.rank = (1 - p) * w by rw [rank, he]; rfl]
  exact hh

/-- If the horizon is reached, the entire nominal availability must fit under the bill. -/
theorem Plan.bound (H : Plan D C W) (ht : 1 ≤ ∫ z in (0 : ℝ)..1, speed s z)
    (hm : Menu D C W P) (hb : Book P B) : availability C W ≤ B := by
  rw [H.available s]
  exact (single_stage (H.tariff.adjust _) (H.cover s ht hm hb)).trans ((H.savings s ht).cost hb)

end ProphetSeparation.Calibration

module

public import ProphetSeparation.Calibration.Increase
public import ProphetSeparation.Calibration.Marginal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The one-stage reduction to a common rank price

The marginal comparison replaces the remaining law by a point mass
at the current score. The price is shared by every label and rank,
so any common charge for clock deficit is paid exactly once.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration


open Set

open Clock intervalIntegral

/-- Price per unit rank after coalescing at score w. -/
def Drift.quote (D : Drift) (C : ℝ → ℝ) (p w : ℝ) :=
  D.marginal C p (D.start p 1 w) w / w

/-- A single continuous nonnegative price, including a common overhead. -/
structure Cover (D : Drift) (C P : ℝ → ℝ) (c : ℝ) : Prop where
  cont : Continuous P
  nonneg : ∀ R ∈ Icc (0 : ℝ) 1, 0 ≤ P R
  price : ∀ p ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioc (0 : ℝ) 1, 7 / 25 ≤ D.start p 1 w →
    D.quote C p w + c ≤ P ((1 - p) * w)

variable {n : ℕ} {I : Instance n} {hn : 0 < n} {s : Schedule I (priority hn) (720 / 1000)}
    {P C : ℝ → ℝ} {c : ℝ}

theorem Cover.mono {D : Drift} (H : Cover D C P c) :
    MonotoneOn (areaTo P) (Icc 0 1) := by
  intro x hx y hy hxy
  apply sub_nonneg.mp
  rw [areaTo_sub H.cont]
  exact integral_nonneg hxy fun z hz ↦ H.nonneg z (Icc_subset_Icc hx.1 hy.2 hz)

theorem Cover.marginal (H : Cover (actual s) C P c) (hc : Tariff C)
    {p u w : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioc (0 : ℝ) 1)
    (hw : w ∈ Ioc (0 : ℝ) 1) (ha : 7 / 25 ≤ (actual s).start p u w) :
    (actual s).marginal C p ((actual s).start p u w) w + c * w ≤ P ((1 - p) * w) * w := by
  have hv : (actual s).Valid p ((actual s).start p u w) w :=
    ⟨⟨hp.1.le, hp.2.le⟩, ha, hw, ((actual s).terminal_start hp.1.le hu.1 hw.1.le).trans_le hu.2⟩
  have he := ((actual s).le_start_iff hp.1.le zero_lt_one hw.1.le hv.pos).mpr hv.top
  have ht := H.price p hp w hw (ha.trans he)
  rw [Drift.quote] at ht
  have hb := mul_le_mul_of_nonneg_right ht hw.1.le
  rw [add_mul, div_mul_cancel₀ _ hw.1.ne'] at hb
  exact le_trans (add_le_add_left (hv.marginal_le hc) _) hb

theorem Cover.pays (H : Cover (actual s) C P c) (hc : Tariff C) :
    Pays (actual s) C (areaTo P) c := by
  intro u hu w hw p q hp hpq hq ha
  let D := actual s
  let F := fun x ↦ D.payment C x u w + x * (c * w) + areaTo P ((1 - x) * w)
  have hf : ContinuousOn F (Icc p q) := by
    have he := (D.payment_cont hu hw hc.cont).mono (show Icc p q ⊆ Ici 0 from
      fun _ hx ↦ hp.trans hx.1)
    exact (he.add (continuousOn_id.mul continuousOn_const)).add
      ((areaTo_cont H.cont).comp_continuousOn
        ((continuousOn_const.sub continuousOn_id).mul continuousOn_const))
  have hd (x : ℝ) (hx : x ∈ Ioo p q) :
      HasDerivAt F (D.marginal C x (D.start x u w) w + c * w - P ((1 - x) * w) * w) x := by
    have ht := D.payment_deriv (hp.trans_lt hx.1) hu hw hc.cont
    have he := (areaTo_deriv H.cont ((1 - x) * w)).comp x
      (((hasDerivAt_id' x).const_sub 1).mul_const w)
    convert (ht.fun_add ((hasDerivAt_id' x).mul_const (c * w))).fun_add he using 1
    · rfl
    · ring
  have hm : AntitoneOn F (Icc p q) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hf
    · rw [interior_Icc]
      exact fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro x hx
    rw [(hd x hx).deriv]
    have hl : 7 / 25 ≤ D.start x u w :=
      ha.trans (D.start_anti hu.1 hw.1.le (hp.trans hx.1.le) (hp.trans hpq) hx.2.le)
    exact sub_nonpos.mpr (H.marginal hc ⟨hp.trans_lt hx.1, hx.2.trans_le hq⟩ hu hw hl)
  have he := hm ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq
  unfold F D at he
  linarith only [he]

/-- The full first-eligible calibration reduces to the coalesced unit-rank price. -/
theorem single_stage (hc : Tariff C) (H : Cover (actual s) C P c) :
    (∫ z in (0 : ℝ)..1, C z * residual s z) + c ≤ ∫ R in (0 : ℝ)..1, P R := by
  have hu := weighted_residual_le s hc.cont hc.nonneg H.mono (H.pays hc)
  rwa [areaTo_zero, sub_zero] at hu

end ProphetSeparation.Calibration

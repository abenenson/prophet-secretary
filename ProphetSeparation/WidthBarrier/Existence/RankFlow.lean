module

public import ProphetSeparation.WidthBarrier.Existence.Truncate
public import ProphetSeparation.Upper.Poisson
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Positive perturbation of the rank model

A common positive shift permits zero offers in the original rank law. The
error bound for the truncated recursions is independent of the budget.
`iterates` and `online_le` use the same linear bound in the shift.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open MeasureTheory Set Real
namespace RankTransfer
variable (R : RankStream) {e : ℝ} (he : 0 < e)

/-- Lebesgue measure on the open rank interval. -/
def ranks := volume.restrict (Ioo 0 R.P)

instance : IsFiniteMeasure (ranks R) := by unfold ranks; infer_instance

/-- An offer under a common shift of all prices. -/
def offer (e z : ℝ) := R.a + e + R.b z

theorem offer_int (e : ℝ) : Integrable (offer R e) (ranks R) := by
  exact (integrable_const (R.a+e)).add
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le R.rate_nonneg).mp R.finite)

/-- Push the rank measure forward by the shifted offer. -/
def game : RunningGame where
  a := R.a + e
  d := 0
  Λ := (ranks R).map (offer R e)
  price := add_nonneg R.price_nonneg he.le
  drift := le_rfl
  finite := by infer_instance
  positive := (ae_map_iff (offer_int R e).aemeasurable measurableSet_Ioi).mpr
    ((ae_restrict_mem measurableSet_Ioo).mono fun z hz ↦
      add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos R.price_nonneg he)
        (R.premium_nonneg z hz))
  moment := (integrable_map_measure measurable_id.aestronglyMeasurable
    (offer_int R e).aemeasurable).mpr (offer_int R e)

theorem mass : (ranks R).real univ = R.P := by
  simp [ranks, measureReal_restrict_apply, volume_real_Ioo, max_eq_left R.rate_nonneg]

theorem rate : (game R he).rate = R.P := by
  simp only [RunningGame.rate, game, Measure.real]
  rw [Measure.map_apply_of_aemeasurable (offer_int R e).aemeasurable MeasurableSet.univ,
    preimage_univ]
  exact mass R

theorem response_le {w x y b : ℝ} (hw : w*e ≤ b) (hy : x ≤ y+b) :
    (game R he).response w x ≤ R.response w y + R.P*b := by
  have hf : Integrable (fun z ↦ max (w*offer R e z) x) (ranks R) :=
    ((offer_int R e).const_mul w).sup (integrable_const _)
  have hg : Integrable (fun z ↦ max (w*(R.a+R.b z)) y) (ranks R) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le R.rate_nonneg).mp
      (R.response_integrable w y)
  have hc : R.P*b = ∫ _z, b ∂ranks R := by rw [integral_const, smul_eq_mul, mass]
  simp only [RunningGame.response, game, RankStream.response]
  rw [integral_map (offer_int R e).aemeasurable
    (show Measurable (fun c : ℝ ↦ max (w*c) x) from
      (measurable_const.mul measurable_id').sup measurable_const).aestronglyMeasurable,
    intervalIntegral.integral_of_le R.rate_nonneg, integral_Ioc_eq_integral_Ioo, hc]
  erw [← integral_add hg (integrable_const b)]
  refine integral_mono hf (hg.add (integrable_const _)) fun z ↦ ?_
  dsimp only [offer, Pi.add_apply]
  exact max_le (by linarith [le_max_left (w*(R.a+R.b z)) y])
    (hy.trans (add_le_add (le_max_right _ _) le_rfl))

theorem event_le {f u : ℝ → ℝ} (hf : Continuous f) (hu : Continuous u)
    {K h : ℝ} (hh : h ∈ Icc (0:ℝ) 1)
    (he' : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ u x + K + R.P*(K*x)) :
    (game R he).firstEvent f h ≤ R.firstEvent u h + K*h := by
  let g := game R he
  have hn := g.firstEvent_le_linear (hf.sub hu) (K := K) hh.1 (fun x hx ↦ by
    rw [Pi.sub_apply, show g.rate = R.P from rate R he]
    linarith [he' x ⟨hx.1,hx.2.trans hh.2⟩])
  have eq : g.firstEvent (f-u) h = g.firstEvent f h - g.firstEvent u h := by
    simp only [RunningGame.firstEvent, Pi.sub_apply, mul_sub]
    exact intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [eq, sub_le_iff_le_add'] at hn
  have heq : g.firstEvent u h = R.firstEvent u h := by
    rw [g.factor, show g.rate = R.P from rate R he]; rfl
  rw [heq] at hn
  exact hn

/-- Uniform error coefficient for both truncated paths. -/
def err (e : ℝ) := e + R.P*e

/-- The error grows at most linearly with the remaining time, at every truncation depth. -/
theorem iterates (k : ℕ) {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    (game R he).alone k h ≤ R.alone k h + err R e*h ∧
    (game R he).pending k h ≤ R.pending k h + err R e*h := by
  let g := game R he
  have hK : e ≤ err R e := le_add_of_nonneg_right (mul_nonneg R.rate_nonneg he.le)
  have hk := he.le.trans hK
  induction k generalizing h with
  | zero =>
    simp [RunningGame.alone, RunningGame.pending, RankStream.alone, RankStream.pending,
      mul_nonneg hk hh.1]
  | succ k ih =>
    rw [RunningGame.alone, RunningGame.pending, RankStream.alone, RankStream.pending]
    constructor
    · refine event_le R he
        (continuous_const.add (g.response_continuous continuous_const (g.alone_continuous k)))
        (R.response_continuous continuous_const (R.alone_continuous k)) hh ?_
      intro t ht
      have hr := response_le R he (w := 1) (b := e + err R e*t)
        (by rw [one_mul]; exact le_add_of_nonneg_right (mul_nonneg hk ht.1))
        ((ih ht).1.trans (add_le_add le_rfl (le_add_of_nonneg_left he.le)))
      rw [show (game R he).d = 0 from rfl]
      dsimp only [g, Pi.add_apply]
      unfold err at *
      linarith
    · refine event_le R he
        (((continuous_id'.mul continuous_const).add
            (g.response_continuous continuous_id' (g.pending_continuous k))).add
          (continuous_const.max (g.alone_continuous k)))
        ((R.response_continuous continuous_id' (R.pending_continuous k)).add
          (continuous_const.max (R.alone_continuous k))) hh ?_
      intro t ht
      have hr := response_le R he (w := t) (b := err R e*t)
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hK ht.1) (ih ht).2
      have hm : max (game R he).a (g.alone k t) ≤ max R.a (R.alone k t) + err R e :=
        max_le (add_le_add (le_max_left _ _) hK)
          ((ih ht).1.trans (add_le_add (le_max_right _ _) (mul_le_of_le_one_right hk ht.2)))
      rw [show (game R he).d = 0 from rfl]
      dsimp only [g, Pi.add_apply, Pi.mul_apply] at hm ⊢
      linarith

theorem online_le : (game R he).online ≤ R.online + err R e := by
  simp only [RunningGame.online, RunningGame.Y, one_ne_zero, ↓reduceIte, div_one]
  apply ciSup_le
  intro k
  have h := (iterates R he k (right_mem_Icc.mpr zero_le_one)).2
  rw [mul_one] at h
  exact h.trans (add_le_add (le_ciSup R.pending_bdd k) le_rfl)

end RankTransfer
end ProphetSeparation.WidthBarrier

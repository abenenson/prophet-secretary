module

public import ProphetSeparation.WidthBarrier.Thresholds
public import ProphetSeparation.WidthBarrier.Strips
public import ProphetSeparation.SignCert.Statement
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Tactic.Linarith

/-!
# Base game and negative depletion input

The minimizing game, its regularity, and a negative slice are explicit
mathematical inputs. No comparison of competitive constants is assumed here.
The sign criterion is only one ingredient in constructing such inputs.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open Real MeasureTheory Set Filter Topology

/-- Stream threshold, extending the sure-status path past any stopping time. -/
def threshold (g : RunningGame) (s t : ℝ) :=
  if t ≤ s then g.Y (1-t) else g.X (1-t)

def accept (g : RunningGame) (s t c : ℝ) : ℝ := if threshold g s t < c then 1 else 0

/-- Cumulative qualifying intensity before t at the given sure date. -/
def exposure (g : RunningGame) (μ : Measure ℝ) (s t : ℝ) :=
  ∫ u in (0:ℝ)..t, ∫ c, accept g s u c ∂μ

/-- Conditional probability of survival just before t for a fixed sure date s. -/
def survives (g : RunningGame) (s t : ℝ) :=
  if s < t ∧ g.X (1-s) < g.a then 0 else exp (-exposure g g.Λ s t)

/-- Contribution of a tested mark to the depletion coefficient. -/
def markTerm (g : RunningGame) (ν : Measure ℝ) (s t c : ℝ) :=
  (c - threshold g s t) * accept g s t c * (exposure g ν s t - ν.real (Ioi c))

def depletionTerm (g : RunningGame) (ν : Measure ℝ) (s t : ℝ) :=
  survives g s t * ∫ c, markTerm g ν s t c ∂ν

/-- Average first over the tested mark, then time, then the sure date. -/
def depletion (g : RunningGame) (ν : Measure ℝ) :=
  ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, depletionTerm g ν s t

/-- The minimizer hypothesis requires positive drift, bounded atomless marks
and a common positive lower slope for both thresholds. -/
structure Minimizer where
  g : RunningGame
  bench_pos : 0 < g.benchmark
  minimizes : g.online = c_running * g.benchmark
  drift_pos : 0 < g.d
  atomless : NoAtoms g.Λ
  cap : ℝ
  sure_le : g.a ≤ cap
  marks_le : ∀ᵐ c ∂g.Λ, c ≤ cap
  slope : ℝ
  slope_pos : 0 < slope
  alone_slope : lowerSlope g.X slope
  pending_slope : lowerSlope g.Y slope

/-- A probability distribution with a positive multiple dominated by the stream. -/
structure Slice (g : RunningGame) where
  ν : Measure ℝ
  prob : IsProbabilityMeasure ν
  mass : ℝ
  mass_pos : 0 < mass
  mass_le : mass ≤ 1
  dominated : ENNReal.ofReal mass • ν ≤ g.Λ

attribute [instance] Slice.prob

/-- A base game combines a minimizer with a negative depletion slice.
The theorem `baseGame_nonempty` constructs one from the certified sign
and the limit of slices at the bottom of the stream support. -/
structure BaseGame extends Minimizer where
  slice : Slice g
  negative : depletion g slice.ν < 0


variable (g : RunningGame)

theorem X_meas : Measurable g.X :=
  Measurable.iSup (fun k ↦ (g.alone_continuous k).measurable)

theorem Y_meas : Measurable g.Y :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    ((Measurable.iSup (fun k ↦ (g.pending_continuous k).measurable)).div measurable_id)

theorem threshold_measurable : Measurable fun p : ℝ × ℝ ↦ threshold g p.1 p.2 :=
  Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    ((Y_meas g).comp (measurable_const.sub measurable_snd))
    ((X_meas g).comp (measurable_const.sub measurable_snd))

private lemma accept_meas :
    Measurable fun p : (ℝ × ℝ) × ℝ ↦ accept g p.1.1 p.1.2 p.2 :=
  Measurable.ite (measurableSet_lt ((threshold_measurable g).comp measurable_fst)
    measurable_snd) measurable_const measurable_const

private lemma qualify_meas (μ : Measure ℝ) [SFinite μ] :
    Measurable fun p : ℝ × ℝ ↦ ∫ c, accept g p.1 p.2 c ∂μ :=
  (accept_meas g).stronglyMeasurable.integral_prod_right'.measurable

private lemma interval_meas {F : ℝ → ℝ → ℝ}
    (hF : Measurable fun p : ℝ × ℝ ↦ F p.1 p.2) :
    Measurable fun p : ℝ × ℝ ↦ ∫ u in (0:ℝ)..p.2, F p.1 u := by
  have aux (a b : ℝ × ℝ → ℝ) (ha : Measurable a) (hb : Measurable b) :
      Measurable fun p ↦ ∫ u in Ioc (a p) (b p), F p.1 u := by
    have h : Measurable (fun z : (ℝ × ℝ) × ℝ ↦
        (Ioc (a z.1) (b z.1)).indicator (F z.1.1) z.2) := by
      simp only [Set.indicator, mem_Ioc]
      exact Measurable.ite ((measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hb.comp measurable_fst)))
        (hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) measurable_const
    simpa only [integral_indicator measurableSet_Ioc] using
      (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  exact (aux (fun _ ↦ 0) Prod.snd measurable_const measurable_snd).sub
    (aux Prod.snd (fun _ ↦ 0) measurable_snd measurable_const)

theorem exposure_measurable (μ : Measure ℝ) [SFinite μ] :
    Measurable fun p : ℝ × ℝ ↦ exposure g μ p.1 p.2 :=
  interval_meas (F := fun s u ↦ ∫ c, accept g s u c ∂μ) (qualify_meas g μ)

theorem survives_measurable :
    Measurable fun p : ℝ × ℝ ↦ survives g p.1 p.2 :=
  Measurable.ite ((measurableSet_lt measurable_fst measurable_snd).inter
    (measurableSet_lt ((X_meas g).comp (measurable_const.sub measurable_fst)) measurable_const))
    measurable_const (exposure_measurable g g.Λ).neg.exp

theorem markTerm_measurable (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Measurable fun p : (ℝ × ℝ) × ℝ ↦ markTerm g ν p.1.1 p.1.2 p.2 := by
  have ht : Measurable fun c ↦ ν.real (Ioi c) :=
    Antitone.measurable fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)
  exact ((measurable_snd.sub ((threshold_measurable g).comp measurable_fst)).mul
    (accept_meas g)).mul
      (((exposure_measurable g ν).comp measurable_fst).sub (ht.comp measurable_snd))

theorem depletionTerm_measurable (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Measurable fun p : ℝ × ℝ ↦ depletionTerm g ν p.1 p.2 :=
  (survives_measurable g).mul
    (markTerm_measurable g ν).stronglyMeasurable.integral_prod_right'.measurable

theorem accept_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (s t : ℝ) :
    Integrable (accept g s t) μ := by
  have h : Measurable (accept g s t) := (accept_meas g).comp
    (measurable_const (a := (s,t)) |>.prodMk measurable_id)
  exact Integrable.of_bound h.aestronglyMeasurable 1
    (ae_of_all _ fun c ↦ by unfold accept; split <;> simp)

private lemma qualify_bounds (μ : Measure ℝ) [IsFiniteMeasure μ] (s t : ℝ) :
    (∫ c, accept g s t c ∂μ) ∈ Icc 0 (μ.real univ) := by
  refine ⟨integral_nonneg (fun c ↦ by unfold accept; split <;> simp), ?_⟩
  have h := integral_mono (accept_integrable g μ s t) (integrable_const (1:ℝ))
    (fun c ↦ by unfold accept; split <;> simp)
  simpa using h

theorem exposure_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (s t : ℝ) :
    IntervalIntegrable (fun u ↦ ∫ c, accept g s u c ∂μ) volume 0 t := by
  have hm : Measurable (fun u ↦ ∫ c, accept g s u c ∂μ) :=
    (qualify_meas g μ).comp (measurable_const.prodMk measurable_id)
  rw [intervalIntegrable_iff]
  apply IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable (μ.real univ)
  refine ae_of_all _ fun u ↦ ?_
  have hu := qualify_bounds g μ s u
  rw [Real.norm_of_nonneg hu.1]
  exact hu.2

theorem exposure_bounds (μ : Measure ℝ) [IsFiniteMeasure μ] (s : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : exposure g μ s t ∈ Icc 0 (μ.real univ) := by
  refine ⟨intervalIntegral.integral_nonneg ht.1 (fun u _ ↦ (qualify_bounds g μ s u).1),?_⟩
  have h := intervalIntegral.integral_mono_on ht.1 (exposure_integrable g μ s t)
    (intervalIntegrable_const (c := μ.real univ)) (fun u _ ↦ (qualify_bounds g μ s u).2)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  exact h.trans (mul_le_of_le_one_left measureReal_nonneg ht.2)

theorem survives_bounds (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    survives g s t ∈ Icc 0 1 := by
  unfold survives
  split
  · exact left_mem_Icc.mpr zero_le_one
  exact ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr (exposure_bounds g g.Λ s ht).1)⟩

theorem Slice.absolutelyContinuous {g : RunningGame} (r : Slice g) : r.ν ≪ g.Λ :=
  (Measure.absolutelyContinuous_smul (ENNReal.ofReal_ne_zero_iff.mpr r.mass_pos)).trans
    (Measure.absolutelyContinuous_of_le r.dominated)

section Capped
variable (M : Minimizer) (r : Slice M.g)

theorem mark_bound (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ᵐ c ∂r.ν, ‖markTerm M.g r.ν s t c‖ ≤ M.cap := by
  have hA := exposure_bounds M.g r.ν s ht
  rw [probReal_univ] at hA
  have h' : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hn : 0 ≤ threshold M.g s t := by
    unfold threshold
    split
    · exact (M.g.Y_bounds h').1
    exact (M.g.X_bounds h').1
  filter_upwards [r.absolutelyContinuous.ae_le M.marks_le] with c hc
  have hu : r.ν.real (Ioi c) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hd : |exposure M.g r.ν s t - r.ν.real (Ioi c)| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨sub_le_self _ measureReal_nonneg |>.trans hA.2,
      (sub_le_self _ hA.1).trans hu⟩
  unfold markTerm accept
  split
  next h =>
    rw [mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (sub_pos.mpr h)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr h.le) hd).trans ((sub_le_self _ hn).trans hc)
  simp [M.g.price.trans M.sure_le]


theorem mark_integrable (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (markTerm M.g r.ν s t) r.ν := by
  have h : Measurable (markTerm M.g r.ν s t) :=
    (markTerm_measurable M.g r.ν).comp ((measurable_const (a := (s,t))).prodMk measurable_id)
  exact Integrable.of_bound h.aestronglyMeasurable _ (mark_bound M r s ht)

theorem depletion_bound (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖depletionTerm M.g r.ν s t‖ ≤ M.cap := by
  have h := survives_bounds M.g s ht
  rw [depletionTerm, norm_mul, Real.norm_of_nonneg h.1]
  refine (mul_le_of_le_one_left (norm_nonneg _) h.2).trans ?_
  simpa using norm_integral_le_of_norm_le_const (mark_bound M r s ht)

/-- The cap bounds the integrand in absolute value even when a tested mark
is far above threshold. A finite first moment alone would not supply this
uniform bound. The result needs no sign assumption. -/
theorem depletion_integrable :
    Measurable (fun p : ℝ × ℝ ↦ depletionTerm M.g r.ν p.1 p.2) ∧
    (∀ p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1,
      ‖depletionTerm M.g r.ν p.1 p.2‖ ≤ M.cap) ∧
    IntegrableOn (fun p : ℝ × ℝ ↦ depletionTerm M.g r.ν p.1 p.2)
      (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) (volume.prod volume) := by
  have hm := depletionTerm_measurable M.g r.ν
  refine ⟨hm,fun p hp ↦ depletion_bound M r _ hp.2,?_⟩
  refine IntegrableOn.of_bound ((isCompact_Icc.prod isCompact_Icc).measure_lt_top)
    hm.aestronglyMeasurable M.cap ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  exact depletion_bound M r _ hp.2

/-- Every nested integral in depletion exists, including the outer average
over sure dates. -/
theorem depletion_iterated :
    (∀ s t, t ∈ Icc (0:ℝ) 1 → Integrable (markTerm M.g r.ν s t) r.ν) ∧
    (∀ s, IntervalIntegrable (depletionTerm M.g r.ν s) volume 0 1) ∧
    IntervalIntegrable (fun s ↦ ∫ t in (0:ℝ)..1, depletionTerm M.g r.ν s t) volume 0 1 := by
  have hi (s : ℝ) : IntervalIntegrable (depletionTerm M.g r.ν s) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    have hm : Measurable (depletionTerm M.g r.ν s) :=
      (depletionTerm_measurable M.g r.ν).comp (measurable_const.prodMk measurable_id)
    refine IntegrableOn.of_bound measure_Icc_lt_top hm.aestronglyMeasurable M.cap ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact depletion_bound M r s ht
  refine ⟨fun s t ht ↦ mark_integrable M r s ht,hi,?_⟩
  simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  have hm := (depletionTerm_measurable M.g r.ν).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc 0 1))
  refine IntegrableOn.of_bound measure_Icc_lt_top hm.aestronglyMeasurable M.cap ?_
  refine ae_of_all _ fun s ↦ ?_
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0:ℝ) 1)
    measure_Ioc_lt_top (fun t ht ↦ depletion_bound M r s (Ioc_subset_Icc_self ht))
  simpa using hb

end Capped


/-- Positive coefficient of the leading deficit. -/
def BaseGame.deficit (G : BaseGame) := -(G.slice.mass ^ 2 * depletion G.g G.slice.ν)

theorem BaseGame.deficit_pos (G : BaseGame) : 0 < G.deficit :=
  neg_pos.mpr (mul_neg_of_pos_of_neg (pow_pos G.slice.mass_pos _) G.negative)

open SignCert

/-- Sufficient input to select a negative slice from the sign criterion.
The tail distributions are intended to be normalized restrictions to shrinking
intervals at the bottom of the support. The scale is survival S(1 − B) times
the reward normalization. The domain and weight bounds, the two vanishing
integrals and convergence of the slices are hypotheses. The sign certificate
proves the row implication alone. -/
structure SliceLimit extends Minimizer where
  P : ℝ
  A : ℝ
  B : ℝ
  W : ℝ → ℝ
  domain : Domain P A B
  weight : Weight P A B W
  first : (∫ x in (0:ℝ)..1, W x * c₁ P A B x) = 0
  second : (∫ x in (0:ℝ)..1, W x * c₂ P A B x) = 0
  tail : ℕ → Slice g
  scale : ℝ
  scale_pos : 0 < scale
  limit : Tendsto (fun i ↦ depletion g (tail i).ν) atTop
    (𝓝 (scale * ∫ x in (0:ℝ)..1, W x * jRow P A B x))

theorem SliceLimit.eventually_negative (p : SliceLimit) (h : SignCert.Sign) :
    ∀ᶠ i in atTop, depletion p.g (p.tail i).ν < 0 :=
  p.limit.eventually (gt_mem_nhds
    (mul_neg_of_pos_of_neg p.scale_pos (h p.domain p.weight p.first p.second)))

/-- Apply the row sign to the supplied limit. No minimizer or limit is inferred
from the sign alone. -/
def SliceLimit.toBaseGame (p : SliceLimit) (h : SignCert.Sign) : BaseGame :=
  let e := (p.eventually_negative h).exists
  ⟨p.toMinimizer, p.tail e.choose, e.choose_spec⟩

end ProphetSeparation.WidthBarrier

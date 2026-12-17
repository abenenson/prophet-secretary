module

public import ProphetSeparation.WidthBarrier.Strips
import Mathlib.Tactic.Linarith

/-!
# Integrating over a current observation

Resample the current date and value independently, leaving the other
coordinates unchanged. In particular there is no conditioning on the rank,
the controller state, or survival. Integrate the two status estimates in the
current date before summing the ordinary-mark probabilities.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open MeasureTheory Finset
variable {n k S : ℕ}

/-- Law of the date of one label. -/
def dateLaw := volume.restrict (Set.Ioc (0:ℝ) 1)

instance : IsProbabilityMeasure dateLaw := ⟨by simp [dateLaw,Real.volume_Ioc]⟩

/-- Plant the current date t and value v. -/
def observeAt (j : Fin n) (t v : ℝ) (z : Sample n) : Sample n :=
  (Function.update z.1 j t, Function.update z.2 j v)

variable (I : General.Instance n)

private lemma replace_clock (j : Fin n) :
    MeasurePreserving (fun p : ℝ × Sample n ↦ (Function.update p.2.1 j p.1,p.2.2))
      (dateLaw.prod (sampleLaw I)) (sampleLaw I) := by
  have h := (refresh (fun _ : Fin n ↦ dateLaw) j).comp Measure.measurePreserving_swap
  have g := (h.prod (MeasurePreserving.id (Measure.pi I.law))).comp
    (measurePreserving_prodAssoc dateLaw (dates n) (Measure.pi I.law)).symm
  exact g

private lemma replace_mark (j : Fin n) :
    MeasurePreserving (fun p : ℝ × Sample n ↦ (p.2.1,Function.update p.2.2 j p.1))
      ((I.law j).prod (sampleLaw I)) (sampleLaw I) := by
  have g := ((MeasurePreserving.id (dates n)).prod (refresh I.law j)).comp
    ((measurePreserving_prodAssoc (dates n) (Measure.pi I.law) (I.law j)).comp
      Measure.measurePreserving_swap)
  exact g

/-- Disintegrate a realization at a current label by planting a fresh mark
and a fresh independent date. -/
theorem observeAt_preserving (j : Fin n) :
    MeasurePreserving
      (fun p : ℝ × ℝ × Sample n ↦ observeAt j p.2.1 p.1 p.2.2)
      ((I.law j).prod (dateLaw.prod (sampleLaw I))) (sampleLaw I) :=
  (replace_mark I j).comp ((MeasurePreserving.id (I.law j)).prod (replace_clock I j))


section Conditioning
variable (j : Fin n) {f : Sample n → ℝ}

/-- A full-sample almost sure statement remains true at almost every
planted observation. -/
theorem observeAt_ae {p : Sample n → Prop} (h : ∀ᵐ z ∂sampleLaw I, p z) :
    ∀ᵐ v ∂I.law j, ∀ᵐ t ∂dateLaw, ∀ᵐ z ∂sampleLaw I, p (observeAt j t v z) :=
  (Measure.ae_ae_of_ae_prod ((observeAt_preserving I j).quasiMeasurePreserving.ae h)).mono
    fun _ hu ↦ Measure.ae_ae_of_ae_prod hu

theorem observeAt_integrable (hi : Integrable f (sampleLaw I)) :
    ∀ᵐ v ∂I.law j, Integrable (fun p : ℝ × Sample n ↦ f (observeAt j p.1 v p.2))
      (dateLaw.prod (sampleLaw I)) :=
  (((observeAt_preserving I j).integrable_comp hi.aestronglyMeasurable).mpr hi).prod_right_ae

/-- Average the planted payoff over the date and all remaining randomness. -/
def markAverage (f : Sample n → ℝ) (v : ℝ) :=
  ∫ q : ℝ × Sample n, f (observeAt j q.1 v q.2) ∂dateLaw.prod (sampleLaw I)

theorem markAverage_integrable (hi : Integrable f (sampleLaw I)) :
    Integrable (markAverage I j f) (I.law j) :=
  (((observeAt_preserving I j).integrable_comp hi.aestronglyMeasurable).mpr hi).integral_prod_left

theorem integrate_observation (hi : Integrable f (sampleLaw I)) {E : Set ℝ}
    (hE : MeasurableSet E) :
    (∫ z in {z : Sample n | z.2 j ∈ E}, f z ∂sampleLaw I) =
      ∫ v in E, markAverage I j f v ∂I.law j := by
  let A := {z : Sample n | z.2 j ∈ E}
  have hA : MeasurableSet A := ((measurable_pi_apply j).comp measurable_snd) hE
  have hp := observeAt_preserving I j
  have hm := integral_map hp.measurable.aemeasurable (f := A.indicator f)
    (by rw [hp.map_eq]; exact (hi.indicator hA).aestronglyMeasurable)
  rw [hp.map_eq] at hm
  erw [← integral_indicator hA, hm, integral_prod _
    ((hp.integrable_comp (hi.indicator hA).aestronglyMeasurable).mpr (hi.indicator hA)),
    ← integral_indicator hE]
  apply integral_congr_ae
  refine ae_of_all _ fun v ↦ ?_
  by_cases h : v ∈ E <;> simp [Set.indicator, A, observeAt, h, markAverage]

end Conditioning

/-- Exactly the status used by the stream threshold. A current sure arrival
uses the post-arrival curve. -/
def surePending (s j : Fin n) (t : ℝ) (z : Sample n) : Bool :=
  decide (j ≠ s ∧ t < z.1 s)

/-- Unnormalized contribution of one sure status, with that status's
probability already included. -/
def byStatus (j s : Fin n) (f : Sample n → ℝ) (v : ℝ) (b : Bool) (t : ℝ) :=
  ∫ z, if surePending s j t z = b then f (observeAt j t v z) else 0 ∂sampleLaw I

private def event (s j : Fin n) (b : Bool) :=
  {p : ℝ × Sample n | surePending s j p.1 p.2 = b}

private lemma event_meas (s j : Fin n) (b : Bool) : MeasurableSet (event s j b) := by
  have h : MeasurableSet {p : ℝ × Sample n | p.1 < p.2.1 s} :=
    measurableSet_lt measurable_fst ((measurable_pi_apply s).comp
      (measurable_fst.comp measurable_snd))
  by_cases hj : j = s
  · cases b <;> simp [event,surePending,hj]
  cases b
  · simp only [event, surePending, decide_eq_false_iff_not, hj, ne_eq, not_false_eq_true,
      true_and]
    exact h.compl
  simpa [event,surePending,hj] using h

theorem byStatus_integral (j s : Fin n) {f : Sample n → ℝ} {v : ℝ}
    (hi : Integrable (fun p : ℝ × Sample n ↦ f (observeAt j p.1 v p.2))
      (dateLaw.prod (sampleLaw I))) :
    (∀ b, Integrable (byStatus I j s f v b) dateLaw) ∧
      markAverage I j f v = ∑ b, ∫ t, byStatus I j s f v b t ∂dateLaw := by
  let F (b : Bool) (p : ℝ × Sample n) :=
    if surePending s j p.1 p.2 = b then f (observeAt j p.1 v p.2) else 0
  have hF (b) : Integrable (F b) (dateLaw.prod (sampleLaw I)) :=
    (hi.indicator (event_meas s j b)).congr
      (ae_of_all _ fun p ↦ by
        by_cases e : surePending s j p.1 p.2 = b <;> simp [F, Set.indicator, event, e])
  refine ⟨fun b ↦ (hF b).integral_prod_left,?_⟩
  have he (b) : (∫ t, byStatus I j s f v b t ∂dateLaw) =
      ∫ p, F b p ∂dateLaw.prod (sampleLaw I) := (integral_prod _ (hF b)).symm
  simp_rw [he]
  rw [← integral_finsetSum _ (fun b _ ↦ hF b)]
  apply integral_congr_ae
  exact ae_of_all _ fun p ↦ by simp [F]

section Strips
variable {l ρ a b : ℝ} {τ : Bool → ℝ → ℝ}

/-- Two strips for each ordinary mark, integrated against its original law. -/
theorem observation_strips (j s : Fin n) {f : Sample n → ℝ} {E : Set ℝ}
    (hE : MeasurableSet E) (hi : Integrable f (sampleLaw I))
    (hl : 0 < l) (hs : ∀ u, lowerSlope (τ u) l) (hm : ∀ u, Measurable (τ u))
    (hρ : 0 < ρ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ᵐ v ∂(I.law j).restrict E, ∀ u, ∀ᵐ t ∂dateLaw,
      byStatus I j s f v u t ≤ a ∧ (0 < |v-τ u (1-t)| →
        byStatus I j s f v u t ≤ b / |v-τ u (1-t)|^3)) :
    (∫ z in {z : Sample n | z.2 j ∈ E}, f z ∂sampleLaw I) ≤
      (I.law j).real E * (2 * ((2*ρ/l)*a + 8*b/(l*ρ^2))) := by
  rw [integrate_observation I j hi hE, ← smul_eq_mul, ← setIntegral_const]
  refine integral_mono_ae (markAverage_integrable I j hi).integrableOn (integrable_const _) ?_
  filter_upwards [ae_restrict_of_ae (observeAt_integrable I j hi), h] with v hv he
  obtain ⟨hi',he'⟩ := byStatus_integral I j s hv
  rw [he']
  have hsum := sum_le_sum (s := univ) fun u _ ↦
    strip_integral hl (hs u) (hm u) v hρ ha hb (hi' u) (he u)
  simpa only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat,
    dateLaw] using hsum


/-- Aggregate the two bounds for the planted correction over all observations.
The two exceptional endpoints are discarded using the reference decisions. -/
theorem ordinary_strips (C : Controller n k S) (free : Option (Fin n))
    (π : TimedPolicy n) (hπ : TimedBorel π) (s : Fin n)
    {prize : ℝ} (hprize : 0 ≤ prize) (hx : ∀ i, ∀ᵐ x ∂I.law i, x ≤ prize)
    (hz : ∀ h j t, π h j t 0 = false) (hp : ∀ h j t, π h j t prize = true)
    (rate : Fin n → ℝ)
    (hr : ∀ i ≠ s, (I.law i).real (Set.Ioo 0 prize) ≤ 1 - Real.exp (-rate i))
    (hl : 0 < l) (hs : ∀ u, lowerSlope (τ u) l) (hm : ∀ u, Measurable (τ u))
    (hρ : 0 < ρ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ j, ∀ᵐ v ∂(I.law j).restrict (Set.Ioo 0 prize), ∀ u, ∀ᵐ t ∂dateLaw,
      let A := byStatus I j s (fun z ↦ changeAt C free π j z *
        (z.2 j - continuation π I j z)) v u t
      A ≤ a ∧ (0 < |v-τ u (1-t)| → A ≤ b / |v-τ u (1-t)|^3)) :
    C.reward I free - timedReward I π ≤
      (1 + ∑ i ∈ univ.erase s, rate i) * (2 * ((2*ρ/l)*a + 8*b/(l*ρ^2))) := by
  refine (ordinary_performance C free π I hπ hprize hx hz hp).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ordinary_mass I s prize rate hr)
    (by positivity : 0 ≤ 2 * ((2*ρ/l)*a + 8*b/(l*ρ^2))))
  rw [sum_mul]
  exact sum_le_sum fun j _ ↦ observation_strips I j s measurableSet_Ioo
    (performance_integrable C free π I hπ j) hl hs hm hρ ha hb (h j)

end Strips

section Planted
open Real (sqrt)
variable (C : Controller n k S) (free : Option (Fin n))
  (j s : Fin n) (t v : ℝ) (u ref : Bool)

theorem observeAt_measurable : Measurable (observeAt j t v) :=
  (measurable_update'.comp (measurable_fst.prodMk measurable_const)).prodMk
    (measurable_update'.comp (measurable_snd.prodMk measurable_const))

/-- Survival and disagreement restricted to one sure status. This includes
the probability of the status and does not normalize by survival. -/
def statusTest (z : Sample n) : ℝ :=
  if surePending s j t z = u then
    disagreement C free j ref (observeAt j t v z).1 (observeAt j t v z).2 else 0

theorem statusTest_mem (z : Sample n) :
    statusTest C free j s t v u ref z ∈ Set.Icc (0:ℝ) 1 := by
  simp only [statusTest, disagreement]
  split_ifs <;> simp

theorem statusTest_measurable : Measurable (statusTest C free j s t v u ref) :=
  Measurable.ite ((measurable_const.prodMk measurable_id) (event_meas s j u))
    ((disagreement_measurable C free j ref).comp (observeAt_measurable j t v)) measurable_const

/-- A threshold decision on one status suffices to rewrite the whole
contribution, also when the current arrival is itself the sure label. -/
theorem byStatus_gain (π : TimedPolicy n) (τ : ℝ)
    (h : ∀ᵐ z ∂sampleLaw I, surePending s j t z = u →
      π (history t (observeAt j t v z).2 (observeAt j t v z).1) j t v = decide (τ < v)) :
    byStatus I j s (fun z ↦ changeAt C free π j z *
      (z.2 j - continuation π I j z)) v u t =
      ∫ z, gain v τ (continuation π I j (observeAt j t v z))
        (statusTest C free j s t v u (decide (τ < v)) z) ∂sampleLaw I := by
  apply integral_congr_ae
  filter_upwards [h] with z hz
  by_cases hu : surePending s j t z = u
  · have e := change_mul_eq_gain C free π j (observeAt j t v z) τ
      (continuation π I j (observeAt j t v z)) (by simpa [observeAt] using hz hu)
    simpa [statusTest,hu,observeAt] using e
  simp [statusTest, hu, gain]

private lemma resample_sure {f : Sample n → ℝ} (hi : Integrable f (sampleLaw I)) :
    (∫ z, f z ∂sampleLaw I) =
      ∫ p : ℝ × Draw n, ∫ x, f (Function.update x s p.1, p.2) ∂dates n
        ∂dateLaw.prod (Measure.pi I.law) := by
  let q (p : ℝ × Draw n × Draw n) := (Function.update p.2.2 s p.1,p.2.1)
  have hq : MeasurePreserving q (dateLaw.prod ((Measure.pi I.law).prod (dates n)))
      (sampleLaw I) := (replace_clock I s).comp
    ((MeasurePreserving.id dateLaw).prod Measure.measurePreserving_swap)
  have h := hq.comp (measurePreserving_prodAssoc dateLaw (Measure.pi I.law) (dates n))
  have he := integral_map h.measurable.aemeasurable (f := f)
    (by rw [h.map_eq]; exact hi.aestronglyMeasurable)
  rw [h.map_eq] at he
  exact he.trans (integral_prod _ ((h.integrable_comp hi.aestronglyMeasurable).mpr hi))

private lemma pair_inj {y : ℝ} (hy : y ≠ t) :
    Set.InjOn (Function.update (fun _ : Fin n ↦ y) j t) (↑({j,s} : Finset _) : Set _) := by
  intro i hi l hl he
  simp only [mem_coe, mem_insert, mem_singleton] at hi hl
  by_cases hj : s = j
  · simp_all
  rcases hi with rfl | rfl <;> rcases hl with rfl | rfl <;>
    simp_all [Function.update, Ne.symm hy]

private lemma pair_plant (x : Draw n) (y : ℝ) :
    Function.update (Function.update x s y) j t =
      plant {j,s} (Function.update (fun _ ↦ y) j t) x := by
  funext i
  by_cases h : i = j <;> by_cases g : i = s <;> simp [plant, Function.update, h, g]


private lemma pending_refresh (R : Finset (Fin n)) (hs : s ∉ R) (x : Draw n) (y : ℝ) :
    pendingCount t R (Function.update x s y) = pendingCount t R x := by
  apply sum_congr rfl
  intro i hi
  have h : i ≠ s := by rintro rfl; contradiction
  simp [pending,h]

/-- Hidden matching with the original marks and a status indicator.
Refresh the sure clock independently and use the fixed-mark bound on
each section. All pending counts here precede conditioning on survival. -/
theorem status_matching {m N : ℕ} (hm : 2 ≤ m) (hN : 4*m ≤ N) (hk : k ≤ m)
    (R Z : Finset (Fin n)) (hR : R.card ≤ m) (hZ : N-1 ≤ Z.card) (hd : Disjoint R Z)
    (hfree : Disjoint (R ∪ Z) free.toFinset) (hU : Disjoint (R ∪ Z) {j,s})
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    {L : ℝ} (hL : 0 ≤ L) (hP : ∀ P : Program m (S+1), (∑ i, |P.corr i|) ≤ L) :
    |∫ z, statusTest C free j s t v u ref z *
      (pendingCount t R z.1 - R.card * (1-t)) ∂sampleLaw I| ≤
      √(k : ℝ) / 2 + L / 2 + m / (2 * √((N-k-1 : ℕ) : ℝ)) := by
  have hs : s ∉ R := fun h ↦ disjoint_left.mp hU (mem_union_left _ h) (by simp)
  have hf : MemLp (statusTest C free j s t v u ref) 2 (sampleLaw I) := by
    refine MemLp.of_bound (statusTest_measurable _ _ _ _ _ _ _ _).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun z ↦ by
      have hz := statusTest_mem C free j s t v u ref z
      rw [Real.norm_of_nonneg hz.1]
      exact hz.2
  have hc : MemLp (pendingCount t R) 2 (dates n) := memLp_finsetSum _ fun i _ ↦ pending_mem t i
  have hg := (hc.sub (memLp_const (R.card * (1 - t)))).comp_measurePreserving
    (measurePreserving_fst (μ := dates n) (ν := Measure.pi I.law))
  have hi := hf.integrable_mul hg
  erw [resample_sure I s hi, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const
    (C := √(k : ℝ) / 2 + L / 2 + m / (2 * √((N-k-1 : ℕ) : ℝ))) ?_).trans (by simp)
  have : NullSingletonClass dateLaw := by unfold dateLaw; infer_instance
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (dateLaw.ae_ne t)] with p hpt
  rw [Real.norm_eq_abs]
  have h := hidden_matching C free (Function.update p.2 j v) hm hN hk R Z hR hZ hd hfree hU
    (pair_inj j s t hpt) j (by simp) (by simpa using ht) ref hP
  simp only [Function.update_self] at h
  by_cases hu : decide (j ≠ s ∧ t < p.1) = u
  · simpa [statusTest, surePending, hu, observeAt, pair_plant, pending_refresh s t R hs] using h
  simp only [Pi.mul_apply, statusTest, surePending, Function.update_self, hu, ↓reduceIte, zero_mul,
    integral_zero, abs_zero]
  positivity

end Planted
end ProphetSeparation.WidthBarrier

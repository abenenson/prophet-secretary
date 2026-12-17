module

public import ProphetSeparation.WidthBarrier.MarkRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Qualifying rates of the two populations

Use the one-label estimate for both the hazard and the hazard tested
against surplus. The special population needs one more term at time
zero. All constants depend only on the base game.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open MeasureTheory Set Real

variable {n m N : ℕ} (G : BaseGame) (D : Pools n m N)

/-- Common bound on the unscaled intensities. -/
def massBound := G.g.rate + 1

/-- Common bound on ordinary tests, drift and thresholds. -/
def testBound := G.cap + G.g.a + 2 * (G.g.d + G.g.firstMoment) + 1

/-- A sufficient size for both quiet probabilities to exceed one half. -/
structure Large (G : BaseGame) (m N : ℕ) : Prop where
  special : 2 ≤ m
  background : m ≤ N
  rates : 2*(massBound G+1) ≤ (N:ℝ)
  separation : G.cap < prize G N

/-- The ordinary mark function includes the acceptance indicator. The
upgrade at the prize contributes d to first order. -/
structure Probe (G : BaseGame) (N : ℕ) where
  f : ℝ → ℝ
  d : ℝ
  meas : Measurable f
  zero : f 0 = 0
  bounded : ∀ᵐ c ∂G.g.Λ, |f c| ≤ testBound G
  drift : |d| ≤ testBound G
  prize_bound : |f (prize G N) - (N:ℝ)*d| ≤ testBound G


theorem massBound_one : 1 ≤ massBound G := le_add_of_nonneg_left G.g.rate_nonneg

theorem testBound_one : 1 ≤ testBound G := by
  unfold testBound
  linarith [cap_nonneg G,G.g.price,G.g.drift,G.g.firstMoment_nonneg]

theorem threshold_bounds (s : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    threshold G.g s u ∈ Icc 0 (testBound G) := by
  have h : 1-u ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩
  unfold threshold testBound
  split
  · have hy := G.g.Y_bounds h
    exact ⟨hy.1, by linarith [hy.2,cap_nonneg G]⟩
  have hx := G.g.X_bounds h
  have hb := mul_le_of_le_one_right (add_nonneg G.g.drift G.g.firstMoment_nonneg) h.2
  exact ⟨hx.1,by linarith [hx.2,cap_nonneg G,G.g.price,G.g.drift,G.g.firstMoment_nonneg]⟩

namespace Large
variable {G} (H : Large G m N)
include H

theorem pos : 0 < m := by have := H.special; omega

theorem bg_pos : 0 < N := (H.pos).trans_le H.background

end Large

variable {G D}

theorem fixedTest_ordinary (hb : G.cap < prize G N) (s : ℝ) {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) {x : ℝ} (hx : x ≤ G.cap) :
    (fixedTest G N s).take u x = decide (threshold G.g s u < x) := by
  by_cases h : x = 0
  · subst x
    simp [fixedTest,((cap_nonneg G).trans_lt hb).ne,(threshold_bounds G s hu).1.not_gt]
  simp [fixedTest,(hx.trans_lt hb).ne,h]

namespace Probe
variable (G) (N : ℕ) (hb : G.cap < prize G N) (s : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)

def arrival : Probe G N where
  f x := if (fixedTest G N s).take u x then 1 else 0
  d := 0
  meas := Measurable.ite ((measurable_const.prodMk measurable_id) (fixedTest G N s).borel)
    measurable_const measurable_const
  zero := by simp [fixedTest,((cap_nonneg G).trans_lt hb).ne]
  bounded := ae_of_all _ fun x ↦ by
    split <;> simp [testBound_one G,zero_le_one.trans (testBound_one G)]
  drift := by simpa using zero_le_one.trans (testBound_one G)
  prize_bound := by simpa [fixedTest] using testBound_one G

def surplus : Probe G N where
  f x := if (fixedTest G N s).take u x then x - threshold G.g s u else 0
  d := G.g.d
  meas := Measurable.ite ((measurable_const.prodMk measurable_id) (fixedTest G N s).borel)
    (measurable_id.sub measurable_const) measurable_const
  zero := by simp [fixedTest,((cap_nonneg G).trans_lt hb).ne]
  bounded := by
    filter_upwards [G.marks_le] with x hx
    rw [fixedTest_ordinary hb s hu hx]
    split
    next h =>
      rw [abs_of_pos (sub_pos.mpr (of_decide_eq_true h))]
      exact ((sub_le_self _ (threshold_bounds G s hu).1).trans hx).trans (by
        unfold testBound
        linarith [G.g.price,G.g.drift,G.g.firstMoment_nonneg])
    simpa using zero_le_one.trans (testBound_one G)
  drift := by
    rw [abs_of_nonneg G.g.drift,testBound]
    linarith [cap_nonneg G,G.g.price,G.g.drift,G.g.firstMoment_nonneg]
  prize_bound := by
    simp [fixedTest,prize,sub_right_comm _ (threshold G.g s u),
      abs_of_nonneg (threshold_bounds G s hu).1,(threshold_bounds G s hu).2]

end Probe


variable (G D)

theorem residual_ac : residualIntensity G ≪ G.g.Λ :=
  Measure.absolutelyContinuous_of_le Measure.sub_le

theorem residual_mass : (residualIntensity G).real univ ≤ massBound G :=
  (ENNReal.toReal_mono (measure_ne_top G.g.Λ univ) (Measure.sub_le univ)).trans
    (le_add_of_nonneg_right zero_le_one)

namespace Probe
variable {G} (p : Probe G N)

theorem integral_on {μ : Measure ℝ} [IsFiniteMeasure μ] (h : μ ≪ G.g.Λ) :
    Integrable p.f μ :=
  Integrable.of_bound p.meas.aestronglyMeasurable (testBound G)
    (by filter_upwards [h.ae_le p.bounded] with x hx; rwa [Real.norm_eq_abs])

theorem integral_maximum (i : Fin n) : Integrable p.f (maximumLaw (intensity G D i)) := by
  refine Integrable.of_bound p.meas.aestronglyMeasurable (testBound G)
    (maximumLaw_ae _ ?_ ?_)
  · rw [p.zero,norm_zero]
    exact zero_le_one.trans (testBound_one G)
  filter_upwards [(intensity_ac G D i).ae_le p.bounded] with x hx
  rwa [Real.norm_eq_abs]

theorem special_eq {i : Fin n} (hi : i ∈ D.R) :
    (∫ x, p.f x ∂offerLaw G D i) =
      G.slice.mass / m * ∫ x, damp G.slice.ν (G.slice.mass / m) p.f x ∂G.slice.ν := by
  have h := p.integral_maximum D i
  simp only [offerLaw,D.special_ne hi,hi,↓reduceIte,intensity,specialIntensity] at h ⊢
  exact scaled_maximum (div_nonneg G.slice.mass_pos.le (Nat.cast_nonneg _)) h p.zero

theorem background_eq (hN : 0 < N) {i : Fin n} (hi : i ∈ D.Z) :
    (∫ x, p.f x ∂offerLaw G D i) =
      (1-prizeChance N)*((1/(N:ℝ)) *
        ∫ x, damp (residualIntensity G) (1/(N:ℝ)) p.f x ∂residualIntensity G) +
        prizeChance N * p.f (prize G N) := by
  have h := p.integral_maximum D i
  rw [offerLaw,ite_eq_right (D.background_ne hi),ite_eq_right (Finset.disjoint_right.mp D.apart hi),
    upgrade_integral (prizeChance_mem hN) h]
  simp only [intensity,Finset.disjoint_right.mp D.apart hi,↓reduceIte,backgroundIntensity] at h ⊢
  rw [scaled_maximum (by positivity) h p.zero]

end Probe

private lemma rate_le (I : General.Instance n) (q : Test) (h0 : ∀ u, q.take u 0 = false)
    (i : Fin n) (u : ℝ) : q.rate I i u ≤ (I.law i).real (Ioi 0) := by
  rw [← integral_indicator_one measurableSet_Ioi]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by dsimp; split <;> simp)
    ((integrable_const _).indicator measurableSet_Ioi) ?_
  filter_upwards [I.nonneg i] with x hx
  rcases hx.eq_or_lt with e|e
  · subst x
    simp [h0]
  simp [Set.indicator,e]
  split <;> simp

private lemma base_qualify (q : Test) (h0 : ∀ u, q.take u 0 = false)
    (hN : 0 < N) (hb : G.cap < prize G N) {i : Fin n} (hi : i ≠ D.s) (u : ℝ) :
    q.rate (unrounded G D hN hb) i u ≤ 1 -
      (1 - if i ∈ D.R then 0 else prizeChance N) * exp (-(intensity G D i).real univ) := by
  refine (rate_le _ q h0 i u).trans ?_
  have hz := maximumLaw_positive_mass _ (intensity_positive G D i)
  have hf := prizeChance_mem hN
  by_cases h : i ∈ D.R
  · simpa [unrounded,offerLaw,hi,h] using hz.le
  have hx := upgrade_integral (b := prize G N) (μ := maximumLaw (intensity G D i))
    hf (show Integrable ((Ioi 0).indicator (1 : ℝ → ℝ)) _ from
      (integrable_const (1:ℝ)).indicator measurableSet_Ioi)
  have he : prize G N ∈ Ioi 0 := (cap_nonneg G).trans_lt hb
  rw [integral_indicator_one measurableSet_Ioi,integral_indicator_one measurableSet_Ioi,hz,
    Set.indicator_of_mem he,Pi.one_apply] at hx
  simp only [unrounded,offerLaw,hi,h,↓reduceIte,hx]
  linarith

private lemma fixed_zero (hb : G.cap < prize G N) (s u : ℝ) :
    (fixedTest G N s).take u 0 = false := by
  simp [fixedTest,((cap_nonneg G).trans_lt hb).ne]

private lemma quiet_of_rate (q : Test) (I : General.Instance n) {i : Fin n}
    {t u L : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc t 1) (hf : ∀ x, q.rate I i x ≤ L) :
    quiet t (q.rate I i) u ∈ Icc (1-L) 1 :=
  quiet_bounds ht ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr
    (IntegrableOn.mono_set (q.rate_integrable I i) (Ioc_subset_Ioc ht.1 le_rfl)))
    ((q.rate_nonneg I i 0).trans (hf 0)) (fun x _ ↦ ⟨q.rate_nonneg I i x,hf x⟩) hu

/-- Every ordinary population has a positive probability of no mark and
no upgrade. This already excludes vanishing denominators at N = 2. -/
theorem unrounded_positiveQuiet (hN : 0 < N) (hb : G.cap < prize G N) (hn : 2 ≤ N)
    {A : Finset (Fin n)} (ha : D.s ∉ A) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    positiveQuiet G (unrounded G D hN hb) N A t := by
  intro s _ u hu i hi
  have hne : i ≠ D.s := fun he ↦ ha (he ▸ hi)
  have hr := base_qualify G D _ (fixed_zero G hb s) hN hb hne
  have hp : prizeChance N < 1 := by
    have hn' : (1:ℝ) < N := by exact_mod_cast hn
    exact pow_lt_one₀ (by positivity) (one_div_lt_one_div_of_lt zero_lt_one hn' |>.trans_eq
      (one_div_one (G := ℝ))) (by decide)
  refine lt_of_lt_of_le ?_ (quiet_of_rate _ _ ht hu hr).1
  rw [sub_sub_cancel]
  exact mul_pos (sub_pos.mpr (by split <;> first | exact hp | norm_num)) (exp_pos _)

/-- Exact reference identity for the hard instance with no hazard premise. -/
theorem unrounded_correction (hN : 0 < N) (hb : G.cap < prize G N) (hn : 2 ≤ N) :
    let I := unrounded G D hN hb
    timedReward I (reference G D) =
      G.g.online + ∫ s in (0:ℝ)..1, ∫ u in (0:ℝ)..1, correction G I N (D.R ∪ D.Z) s u :=
  reference_correction G D hN hb
    (unrounded_positiveQuiet G D hN hb hn (by simp [D.cover]) ⟨le_rfl,zero_le_one⟩)

variable {G} (H : Large G m N)

def Large.game (H : Large G m N) := unrounded G D H.bg_pos H.separation

theorem Large.quiet (H : Large G m N) {A : Finset (Fin n)} (ha : D.s ∉ A)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : positiveQuiet G (H.game D) N A t :=
  unrounded_positiveQuiet G D H.bg_pos H.separation (H.special.trans H.background) ha ht

theorem special_quiet {i : Fin n} (hi : i ∈ D.R) (s : ℝ) {t u : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc t 1) :
    let q := quiet t ((fixedTest G N s).rate (H.game D) i) u
    q ∈ Icc (1 - G.slice.mass / m) 1 ∧ 1/2 ≤ q := by
  have hr (x) : (fixedTest G N s).rate (H.game D) i x ≤ G.slice.mass / m := by
    refine (base_qualify G D _ (fixed_zero G H.separation s) H.bg_pos H.separation
      (D.special_ne hi) x).trans ?_
    simp [hi,intensity,specialIntensity,Measure.real,
      ENNReal.toReal_ofReal (div_nonneg G.slice.mass_pos.le (Nat.cast_nonneg m))]
    linarith [add_one_le_exp (-(G.slice.mass / m))]
  have h := quiet_of_rate _ _ ht hu hr
  refine ⟨h,le_trans ?_ h.1⟩
  have hm : (2:ℝ) ≤ m := by exact_mod_cast H.special
  have he := (div_le_div_of_nonneg_right G.slice.mass_le (Nat.cast_nonneg m)).trans
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hm)
  linarith

theorem background_quiet {i : Fin n} (hi : i ∈ D.Z) (s : ℝ) {t u : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc t 1) :
    let q := quiet t ((fixedTest G N s).rate (H.game D) i) u
    q ∈ Icc (1 - 1/(N:ℝ)*(massBound G+1)) 1 ∧ 1/2 ≤ q := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast H.bg_pos
  have h1 : 1/(N:ℝ) ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast H.bg_pos)
  have hp := prizeChance_mem H.bg_pos
  have hr (x) : (fixedTest G N s).rate (H.game D) i x ≤ 1/(N:ℝ)*(massBound G+1) := by
    refine (base_qualify G D _ (fixed_zero G H.separation s) H.bg_pos H.separation
      (D.background_ne hi) x).trans ?_
    have hne := Finset.disjoint_right.mp D.apart hi
    rw [ite_eq_right hne]
    have h : (intensity G D i).real univ ≤ 1/(N:ℝ)*massBound G := by
      simpa [intensity,hne,backgroundIntensity,Measure.real] using
        mul_le_mul_of_nonneg_left (residual_mass G) (by positivity : 0 ≤ 1/(N:ℝ))
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-(intensity G D i).real univ))
      (sub_nonneg.mpr hp.2)
    have hd : prizeChance N ≤ 1/(N:ℝ) := by
      rw [prizeChance,sq]
      exact mul_le_of_le_one_right (by positivity) h1
    linarith [mul_nonneg hp.1 (measureReal_nonneg (μ := intensity G D i) (s := univ))]
  have h := quiet_of_rate _ _ ht hu hr
  refine ⟨h,le_trans ?_ h.1⟩
  rw [one_div (N:ℝ),inv_mul_eq_div]
  have hz : (massBound G+1) / N ≤ 1 / 2 :=
    (div_le_div_iff₀ hn (by norm_num : (0:ℝ) < 2)).mpr (by linarith [H.rates])
  linarith

def labelConstant (G : BaseGame) := rateConstant (testBound G) (massBound G)

theorem labelConstant_nonneg (G : BaseGame) : 0 ≤ labelConstant G := by
  have h₁ := zero_le_one.trans (testBound_one G)
  have h₂ := zero_le_one.trans (massBound_one G)
  unfold labelConstant rateConstant
  positivity

theorem special_scale (_H : Large G m N) :
    G.slice.mass / m ∈ Icc (0:ℝ) (1/(m:ℝ)) :=
  ⟨div_nonneg G.slice.mass_pos.le (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right G.slice.mass_le (Nat.cast_nonneg _)⟩

theorem special_unit (H : Large G m N) : G.slice.mass / m ∈ Icc (0:ℝ) 1 :=
  ⟨(special_scale H).1,(special_scale H).2.trans ((div_le_one
    (Nat.cast_pos.mpr H.pos : (0:ℝ) < m)).mpr (by exact_mod_cast H.pos))⟩

/-- One conditional moment at an ordinary label. -/
def conditionalRate (p : Probe G N) (t s u : ℝ) (i : Fin n) :=
  (∫ x, p.f x ∂offerLaw G D i) / quiet t ((fixedTest G N s).rate (H.game D) i) u

theorem special_error (p : Probe G N) {i : Fin n} (hi : i ∈ D.R) (s : ℝ) {t u : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc t 1) :
    |conditionalRate D H p t s u i - G.slice.mass / m * (∫ x, p.f x ∂G.slice.ν)| ≤
      labelConstant G * (1/(m:ℝ))^2 := by
  obtain ⟨hq,hhalf⟩ := special_quiet D H hi s ht hu
  have hr := special_unit H
  have hf : ∀ᵐ x ∂G.slice.ν, |p.f x| ≤ testBound G := G.slice.absolutelyContinuous.ae_le p.bounded
  have hM := zero_le_one.trans (testBound_one G)
  have hP := zero_le_one.trans (massBound_one G)
  have he := rate_error (p := 0) (d := 0) (b := 0)
    hr.1 hM (P := massBound G) (by rw [probReal_univ]; exact massBound_one G)
    ⟨le_rfl,sq_nonneg _⟩ zero_le_one (by simpa using hM)
    (by simp [mul_nonneg hM (sq_nonneg _)])
    ⟨le_trans (sub_le_sub_left (le_mul_of_one_le_right hr.1
      (le_add_of_nonneg_left hP)) _) hq.1,hq.2⟩ hhalf hr.2
    (p.integral_on G.slice.absolutelyContinuous) hf
  rw [conditionalRate,p.special_eq D hi]
  simp only [sub_zero,one_mul,zero_mul,add_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 (special_scale H).2 2)
      (labelConstant_nonneg G))

theorem background_error (p : Probe G N) {i : Fin n} (hi : i ∈ D.Z) (s : ℝ) {t u : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc t 1) :
    |conditionalRate D H p t s u i - 1/(N:ℝ) *
      ((∫ x, p.f x ∂residualIntensity G) + p.d)| ≤ labelConstant G * (1/(N:ℝ))^2 := by
  obtain ⟨hq,hhalf⟩ := background_quiet D H hi s ht hu
  have hn : 0 < (N:ℝ) := by exact_mod_cast H.bg_pos
  have hp := prizeChance_mem H.bg_pos
  have h₀ : prizeChance N * p.f (prize G N) - 1/(N:ℝ)*p.d =
      (p.f (prize G N) - N*p.d)*(1/(N:ℝ))^2 := by unfold prizeChance; field_simp
  rw [conditionalRate,p.background_eq D H.bg_pos hi]
  refine rate_error (by positivity) (zero_le_one.trans (testBound_one G)) (residual_mass G)
    ⟨hp.1,le_rfl⟩ hp.2 p.drift ?_ hq hhalf ((div_le_one hn).mpr (by exact_mod_cast H.bg_pos))
    (p.integral_on (residual_ac G)) ((residual_ac G).ae_le p.bounded)
  rw [h₀,abs_mul,abs_of_nonneg (sq_nonneg (1/(N:ℝ)))]
  exact mul_le_mul_of_nonneg_right p.prize_bound (sq_nonneg _)

theorem arrival_ae (hb : G.cap < prize G N) (s : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    (Probe.arrival G N hb s (u := u)).f =ᵐ[G.g.Λ] accept G.g s u := by
  filter_upwards [G.marks_le] with x hx
  simp [Probe.arrival,fixedTest_ordinary hb s hu hx,accept]

theorem surplus_ae (hb : G.cap < prize G N) (s : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    (Probe.surplus G N hb s hu).f =ᵐ[G.g.Λ]
      fun x ↦ (x - threshold G.g s u)*accept G.g s u x := by
  filter_upwards [G.marks_le] with x hx
  simp [Probe.surplus,fixedTest_ordinary hb s hu hx,accept]

private lemma rate_approx {i : Fin n} (hi : i ∈ D.R) (s : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    |(fixedTest G N s).rate (H.game D) i u -
      G.slice.mass / m * ∫ x, accept G.g s u x ∂G.slice.ν| ≤ (G.slice.mass / m)^2 := by
  let p := Probe.arrival G N H.separation s (u := u)
  have he : p.f =ᵐ[G.slice.ν] accept G.g s u :=
    G.slice.absolutelyContinuous.ae_le (arrival_ae H.separation s hu)
  have hf : ∀ᵐ x ∂G.slice.ν, |p.f x| ≤ 1 :=
    ae_of_all _ fun x ↦ by simp [p,Probe.arrival]; split <;> simp
  change |(∫ x, p.f x ∂offerLaw G D i) - _| ≤ _
  rw [p.special_eq D hi,← integral_congr_ae he,← mul_sub,abs_mul,
    abs_of_nonneg (special_unit H).1,sq]
  apply mul_le_mul_of_nonneg_left _ (special_unit H).1
  simpa using damp_error (special_unit H).1 (p.integral_on G.slice.absolutelyContinuous) hf

theorem quiet_approx {i : Fin n} (hi : i ∈ D.R) (s : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    |quiet 0 ((fixedTest G N s).rate (H.game D) i) u -
      (1 - G.slice.mass / m * exposure G.g G.slice.ν s u)| ≤ (G.slice.mass / m)^2 := by
  have hr : IntervalIntegrable ((fixedTest G N s).rate (H.game D) i) volume 0 u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1).mpr (IntegrableOn.mono_set
      ((fixedTest G N s).rate_integrable _ _) (Ioc_subset_Ioc le_rfl hu.2))
  rw [quiet,sub_sub_sub_cancel_left,abs_sub_comm,exposure,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hr ((exposure_integrable G.g G.slice.ν s u).const_mul _),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (G.slice.mass / m)^2)
    ?_).trans ?_
  · rw [uIoc_of_le hu.1]
    intro v hv
    rw [Real.norm_eq_abs]
    exact rate_approx D H hi s ⟨hv.1.le,hv.2.trans hu.2⟩
  · rw [sub_zero,abs_of_nonneg hu.1]
    exact mul_le_of_le_one_right (sq_nonneg _) hu.2

/-- The first-order correction to the special surplus hazard, with its
uniform cubic remainder before summing over the m labels. -/
theorem special_surplus {i : Fin n} (hi : i ∈ D.R) (s : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    let p := Probe.surplus G N H.separation s hu
    let r := G.slice.mass / m
    |conditionalRate D H p 0 s u i -
      (r*(∫ x, p.f x ∂G.slice.ν) + r^2*∫ x, markTerm G.g G.slice.ν s u x ∂G.slice.ν)| ≤
        6*testBound G*(1/(m:ℝ))^3 := by
  let p := Probe.surplus G N H.separation s hu
  obtain ⟨hq,hhalf⟩ := special_quiet D H hi s ⟨le_rfl,zero_le_one⟩ hu
  have hA := exposure_bounds G.g G.slice.ν s hu
  rw [probReal_univ] at hA
  have hM := zero_le_one.trans (testBound_one G)
  have he := slice_expansion hM (special_unit H) hq hhalf hA (quiet_approx D H hi s hu)
    (p.integral_on G.slice.absolutelyContinuous) (G.slice.absolutelyContinuous.ae_le p.bounded)
  have hf : (∫ x, p.f x * (exposure G.g G.slice.ν s u - G.slice.ν.real (Ioi x)) ∂G.slice.ν) =
      ∫ x, markTerm G.g G.slice.ν s u x ∂G.slice.ν := by
    refine integral_congr_ae ?_
    filter_upwards [G.slice.absolutelyContinuous.ae_le (surplus_ae H.separation s hu)] with x hx
    exact congrArg (· * _) hx
  rw [hf] at he
  dsimp only
  rw [conditionalRate,Probe.special_eq D _ hi]
  exact he.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (special_scale H).1 (special_scale H).2 3) (by positivity))

end ProphetSeparation.WidthBarrier

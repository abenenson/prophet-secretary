module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Linarith

/-!
# The running-reward benchmark

One sure offer arrives uniformly, independently of a homogeneous Poisson
stream of positive marks. A constant rate is earned until stopping or expiry.
The first-event recursion truncates the number of observations. Its uniform
bounds apply to all finite intensities with finite first moment.
-/

@[expose] public noncomputable section
namespace ProphetSeparation
open Real MeasureTheory Set

/-- A sure price, running rate and finite intensity measure on positive prices. -/
structure RunningGame where
  a : ℝ
  d : ℝ
  Λ : Measure ℝ
  price : 0 ≤ a
  drift : 0 ≤ d
  finite : IsFiniteMeasure Λ
  positive : ∀ᵐ c ∂Λ, 0 < c
  moment : Integrable id Λ

attribute [instance] RunningGame.finite

namespace RunningGame
variable (g : RunningGame)

/-- Running reward for the full horizon plus the maximum of the sure price
and the stream, expressed by its tail integral. -/
def benchmark := g.d + g.a + ∫ c in Ioi g.a, 1 - exp (-(g.Λ.real (Ioi c)))

def rate := g.Λ.real univ

def firstEvent (f : ℝ → ℝ) (h : ℝ) :=
  ∫ x in (0:ℝ)..h, exp (-(g.rate * (h-x))) * f x

def response (w y : ℝ) := ∫ c, max (w*c) y ∂g.Λ

/-- Stream alone, with at most k further observations. -/
def alone (g : RunningGame) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | k+1 => g.firstEvent fun x ↦ g.d + g.response 1 (g.alone k x)

/-- Remaining time times the truncated value while the sure offer is pending.
The uniform date contributes a running term x·d and an unscaled sure term. -/
def pending (g : RunningGame) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | k+1 => g.firstEvent fun x ↦
      x*g.d + g.response x (g.pending k x) + max g.a (g.alone k x)

def X (h : ℝ) := ⨆ k, g.alone k h
def Y (h : ℝ) := if h = 0 then g.a else (⨆ k, g.pending k h) / h

/-- The differential-equation value, defined by first-event iteration.
The finite hard-instance argument uses the fixed-point equations directly.
It requires no identification with the full online optimum of a continuous
game. The comparison `c_running ≤ c_adaptive` is a separate hypothesis
in the transfer theorems. -/
def online := g.Y 1

end RunningGame

/-- Ratios in the running model, with strictly positive benchmark. -/
def runningRatios : Set ℝ :=
  {r | ∃ g : RunningGame, 0 < g.benchmark ∧ g.online / g.benchmark = r}

/-- The running benchmark is separate from the rank-stream constant. -/
def c_running : ℝ := sInf runningRatios

namespace RunningGame
variable (g : RunningGame)

def firstMoment : ℝ := ∫ c, c ∂g.Λ

theorem firstMoment_nonneg : 0 ≤ g.firstMoment :=
  integral_nonneg_of_ae (g.positive.mono fun _ h ↦ h.le)

theorem response_integrable (w y : ℝ) : Integrable (fun c ↦ max (w*c) y) g.Λ :=
  (g.moment.const_mul w).sup (integrable_const _)

theorem response_mono (w : ℝ) {u v : ℝ} (h : u ≤ v) : g.response w u ≤ g.response w v :=
  integral_mono (g.response_integrable _ _) (g.response_integrable _ _) fun _ ↦ max_le_max le_rfl h

theorem response_bounds {w y : ℝ} (hw : 0 ≤ w) (hy : 0 ≤ y) :
    g.rate * y ≤ g.response w y ∧ g.response w y ≤ w * g.firstMoment + g.rate * y := by
  have hc : (∫ _c, y ∂g.Λ) = g.rate * y := by rw [integral_const, smul_eq_mul]; rfl
  rw [← hc]
  refine ⟨integral_mono (integrable_const _) (g.response_integrable _ _) (fun _ ↦ le_max_right _ _),
    ?_⟩
  rw [firstMoment, ← integral_const_mul,
    ← integral_add (show Integrable (fun c ↦ w*c) g.Λ from g.moment.const_mul _)
      (integrable_const _)]
  apply integral_mono_ae (g.response_integrable _ _)
    ((g.moment.const_mul w).add (integrable_const y))
  filter_upwards [g.positive] with c hc'
  exact max_le (le_add_of_nonneg_right hy) (le_add_of_nonneg_left (mul_nonneg hw hc'.le))


open Filter Topology

theorem response_continuous {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    {w y : E → ℝ} (hw : Continuous w) (hy : Continuous y) :
    Continuous fun t ↦ g.response (w t) (y t) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  let W := |w t| + 1
  let Y := |y t| + 1
  refine continuousAt_of_dominated (F := fun x c ↦ max (w x*c) (y x))
    (Eventually.of_forall fun x ↦ (g.response_integrable _ _).aestronglyMeasurable) ?_
    ((g.moment.abs.const_mul W).add (integrable_const Y)) ?_
  · have hw' : ∀ᶠ x in 𝓝 t, |w x| < W :=
      hw.abs.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
    have hy' : ∀ᶠ x in 𝓝 t, |y x| < Y :=
      hy.abs.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [hw',hy'] with x hx hyx
    exact ae_of_all _ fun c ↦ by
      simp only [Real.norm_eq_abs, Pi.add_apply, id_eq]
      rcases le_total (w x*c) (y x) with h | h
      · rw [max_eq_right h]
        exact hyx.le.trans (le_add_of_nonneg_left
          (mul_nonneg ((abs_nonneg _).trans hx.le) (abs_nonneg _)))
      rw [max_eq_left h, abs_mul]
      exact (mul_le_mul_of_nonneg_right hx.le (abs_nonneg _)).trans
        (le_add_of_nonneg_right ((abs_nonneg _).trans hyx.le))
  exact ae_of_all _ fun c ↦ ((hw.mul continuous_const).max hy).continuousAt

theorem factor (f : ℝ → ℝ) (h : ℝ) :
    g.firstEvent f h = exp (-(g.rate*h)) * ∫ x in (0:ℝ)..h, exp (g.rate*x) * f x := by
  rw [firstEvent, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [← mul_assoc, ← exp_add]
  ring_nf

theorem firstEvent_continuous {f : ℝ → ℝ} (hf : Continuous f) : Continuous (g.firstEvent f) := by
  have hc : Continuous fun x ↦ exp (g.rate*x) * f x := by fun_prop
  rw [show g.firstEvent f = _ from funext (g.factor f)]
  exact (continuous_const.mul continuous_id').neg.rexp.mul
    (intervalIntegral.continuous_primitive (fun a b ↦ hc.intervalIntegrable a b) 0)

theorem alone_continuous (k : ℕ) : Continuous (g.alone k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact g.firstEvent_continuous
      (continuous_const.add (g.response_continuous continuous_const ih))

theorem pending_continuous (k : ℕ) : Continuous (g.pending k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact g.firstEvent_continuous (((continuous_id'.mul continuous_const).add
      (g.response_continuous continuous_id' ih)).add (continuous_const.max (g.alone_continuous k)))

theorem firstEvent_linear (K h : ℝ) :
    g.firstEvent (fun x ↦ K + g.rate * (K*x)) h = K*h := by
  let F (x : ℝ) := exp (-(g.rate*(h-x))) * (K*x)
  have hf (x : ℝ) : HasDerivAt F (exp (-(g.rate*(h-x))) * (K + g.rate*(K*x))) x := by
    have hd := (((hasDerivAt_id' x).const_sub h).const_mul g.rate).neg.exp
    convert hd.mul ((hasDerivAt_id' x).const_mul K) using 1
    simp only [Pi.neg_apply]
    ring
  unfold firstEvent
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hf x)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp [F]

theorem firstEvent_le_linear {f : ℝ → ℝ} (hf : Continuous f) {K h : ℝ} (hh : 0 ≤ h)
    (hu : ∀ x ∈ Icc (0:ℝ) h, f x ≤ K + g.rate * (K*x)) :
    g.firstEvent f h ≤ K*h := by
  refine le_trans ?_ (g.firstEvent_linear K h).le
  unfold firstEvent
  refine intervalIntegral.integral_mono_on hh ?_ ?_ fun x hx ↦
    mul_le_mul_of_nonneg_left (hu x hx) (exp_pos _).le
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem rate_nonneg : 0 ≤ g.rate := measureReal_nonneg

private lemma event_nonneg {f : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hf : ∀ x ∈ Icc (0:ℝ) h, 0 ≤ f x) : 0 ≤ g.firstEvent f h :=
  intervalIntegral.integral_nonneg hh fun x hx ↦ mul_nonneg (exp_pos _).le (hf x hx)

/-- Uniform bounds for both truncated games at every horizon, without
bounded marks, positive stream intensity, or positive running rate. -/
theorem truncation_bounds (k : ℕ) {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    g.alone k h ∈ Icc 0 ((g.d + g.firstMoment)*h) ∧
    g.pending k h ∈ Icc 0 ((g.a + 2*(g.d + g.firstMoment))*h) := by
  have hm := g.firstMoment_nonneg
  have hd := g.drift
  have ha := g.price
  have hr := g.rate_nonneg
  induction k generalizing h with
  | zero =>
    have := hh.1
    exact ⟨⟨le_rfl,by positivity⟩,⟨le_rfl,by positivity⟩⟩
  | succ k ih =>
    have hx {x : ℝ} (hu : x ∈ Icc (0:ℝ) h) : x ∈ Icc (0:ℝ) 1 := ⟨hu.1,hu.2.trans hh.2⟩
    rw [alone, pending]
    refine ⟨⟨g.event_nonneg hh.1 ?_,g.firstEvent_le_linear ?_ hh.1 ?_⟩,
      ⟨g.event_nonneg hh.1 ?_,g.firstEvent_le_linear ?_ hh.1 ?_⟩⟩
    · intro x hu
      have h1 := (ih (hx hu)).1.1
      exact add_nonneg hd ((mul_nonneg hr h1).trans (g.response_bounds zero_le_one h1).1)
    · exact continuous_const.add (g.response_continuous continuous_const (g.alone_continuous k))
    · intro x hu
      have h1 := (ih (hx hu)).1
      linarith [(g.response_bounds zero_le_one h1.1).2,
        mul_le_mul_of_nonneg_left h1.2 hr]
    · intro x hu
      have h1 := (ih (hx hu)).2.1
      exact add_nonneg (add_nonneg (mul_nonneg hu.1 hd)
        ((mul_nonneg hr h1).trans (g.response_bounds hu.1 h1).1)) (ha.trans (le_max_left _ _))
    · exact ((continuous_id'.mul continuous_const).add
        (g.response_continuous continuous_id' (g.pending_continuous k))).add
          (continuous_const.max (g.alone_continuous k))
    · intro x hu
      obtain ⟨hx',hw⟩ := ih (hx hu)
      have ht := (hx hu).2
      have hb : max g.a (g.alone k x) ≤ g.a + (g.d + g.firstMoment) :=
        max_le (by linarith) (hx'.2.trans ((mul_le_of_le_one_right (by positivity) ht).trans
          (le_add_of_nonneg_left ha)))
      linarith only [hb, (g.response_bounds hu.1 hw.1).2, mul_le_mul_of_nonneg_left hw.2 hr,
        mul_le_of_le_one_left hd ht, mul_le_of_le_one_left hm ht]

theorem alone_bdd {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    BddAbove (range fun k ↦ g.alone k h) :=
  ⟨_,forall_mem_range.mpr fun k ↦ (g.truncation_bounds k hh).1.2⟩

theorem pending_bdd {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    BddAbove (range fun k ↦ g.pending k h) :=
  ⟨_,forall_mem_range.mpr fun k ↦ (g.truncation_bounds k hh).2.2⟩

/-- Time times the pending value. -/
def weighted (h : ℝ) := ⨆ k, g.pending k h

theorem X_bounds {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    g.X h ∈ Icc 0 ((g.d + g.firstMoment)*h) :=
  ⟨le_ciSup (g.alone_bdd hh) 0,ciSup_le fun k ↦ (g.truncation_bounds k hh).1.2⟩

theorem weighted_bounds {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    g.weighted h ∈ Icc 0 ((g.a + 2*(g.d+g.firstMoment))*h) :=
  ⟨le_ciSup (g.pending_bdd hh) 0,ciSup_le fun k ↦ (g.truncation_bounds k hh).2.2⟩

theorem Y_bounds {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    g.Y h ∈ Icc 0 (g.a + 2*(g.d+g.firstMoment)) := by
  rw [Y]
  split
  · exact ⟨g.price,le_add_of_nonneg_right (by linarith [g.drift,g.firstMoment_nonneg])⟩
  next e =>
    have hw := g.weighted_bounds hh
    exact ⟨div_nonneg hw.1 hh.1,(div_le_iff₀ (lt_of_le_of_ne hh.1 (Ne.symm e))).mpr hw.2⟩

theorem benchmark_integrable :
    IntegrableOn (fun c ↦ 1 - exp (-(g.Λ.real (Ioi c)))) (Ioi g.a) := by
  have hm : Measurable fun t ↦ g.Λ.real (Ioi t) :=
    Antitone.measurable fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)
  have hi : IntegrableOn (fun t ↦ g.Λ.real (Ioi t)) (Ioi 0) := by
    refine ⟨hm.aestronglyMeasurable,?_⟩
    have he := lintegral_eq_lintegral_meas_lt g.Λ
      (show 0 ≤ᵐ[g.Λ] (id : ℝ → ℝ) from g.positive.mono fun _ h ↦ h.le)
      measurable_id.aemeasurable
    have hf := g.moment.lintegral_lt_top
    rw [he] at hf
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ measureReal_nonneg)]
    simpa [Measure.real, Ioi, id_eq] using hf
  refine (hi.mono_set (Ioi_subset_Ioi g.price)).mono'
    (measurable_const.sub hm.neg.exp).aestronglyMeasurable ?_
  refine ae_of_all _ fun x ↦ ?_
  have hn : 0 ≤ g.Λ.real (Ioi x) := measureReal_nonneg
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hn)))]
  linarith [Real.add_one_le_exp (-(g.Λ.real (Ioi x)))]

end RunningGame

theorem runningRatios_nonempty : runningRatios.Nonempty := by
  let g : RunningGame := ⟨1,0,0,zero_le_one,le_rfl,inferInstance,by simp,by simp⟩
  exact ⟨_,g,by simp [RunningGame.benchmark, g],rfl⟩

theorem runningRatios_nonneg : 0 ∈ lowerBounds runningRatios := by
  rintro _ ⟨g,hp,rfl⟩
  exact div_nonneg (g.Y_bounds (right_mem_Icc.mpr zero_le_one)).1 hp.le

theorem c_running_isGLB : IsGLB runningRatios c_running :=
  isGLB_csInf runningRatios_nonempty ⟨0,runningRatios_nonneg⟩

theorem c_running_nonneg : 0 ≤ c_running := c_running_isGLB.2 runningRatios_nonneg

theorem c_running_le (g : RunningGame) (hp : 0 < g.benchmark) :
    c_running ≤ g.online / g.benchmark := c_running_isGLB.1 ⟨g,hp,rfl⟩

end ProphetSeparation

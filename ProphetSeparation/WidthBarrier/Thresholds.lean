module
public import ProphetSeparation.WidthBarrier.Running
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Continuity and monotonicity of the running-game thresholds

The two truncated values increase to bounded limits. The limiting first-event
equations give regularity in time. For the pending value we compare with
linear upper bounds on each shorter interval before dividing by the horizon.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.RunningGame
open Real MeasureTheory Set Filter Topology
variable (g : RunningGame)


private lemma mono_event {f u : ℝ → ℝ} (hf : Continuous f) (hu : Continuous u)
    {h : ℝ} (hh : 0 ≤ h) (hle : ∀ x ∈ Icc (0:ℝ) h, f x ≤ u x) :
    g.firstEvent f h ≤ g.firstEvent u h := by
  unfold firstEvent
  exact intervalIntegral.integral_mono_on hh
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun x hx ↦ mul_le_mul_of_nonneg_left (hle x hx) (exp_pos _).le)

private def post (k : ℕ) (x : ℝ) := g.d + g.response 1 (g.alone k x)
private def pre (k : ℕ) (x : ℝ) :=
  x*g.d + g.response x (g.pending k x) + max g.a (g.alone k x)

private lemma post_cont (k) : Continuous (g.post k) :=
  continuous_const.add (g.response_continuous continuous_const (g.alone_continuous k))

private lemma pre_cont (k) : Continuous (g.pre k) :=
  ((continuous_id'.mul continuous_const).add
    (g.response_continuous continuous_id' (g.pending_continuous k))).add
      (continuous_const.max (g.alone_continuous k))

private lemma step (k : ℕ) {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    g.alone k h ≤ g.alone (k+1) h ∧ g.pending k h ≤ g.pending (k+1) h := by
  induction k generalizing h with
  | zero =>
    exact ⟨(g.truncation_bounds 1 hh).1.1,(g.truncation_bounds 1 hh).2.1⟩
  | succ k ih =>
    have hu {x : ℝ} (hx : x ∈ Icc (0:ℝ) h) : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans hh.2⟩
    exact ⟨g.mono_event (g.post_cont k) (g.post_cont (k+1)) hh.1 fun x hx ↦
      add_le_add le_rfl (g.response_mono _ (ih (hu hx)).1),
      g.mono_event (g.pre_cont k) (g.pre_cont (k+1)) hh.1 fun x hx ↦
        add_le_add (add_le_add le_rfl (g.response_mono _ (ih (hu hx)).2))
          (max_le_max le_rfl (ih (hu hx)).1)⟩

theorem alone_limit {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    Tendsto (fun k ↦ g.alone k h) atTop (𝓝 (g.X h)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k ↦ (g.step k hh).1) (g.alone_bdd hh)

theorem pending_limit {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    Tendsto (fun k ↦ g.pending k h) atTop (𝓝 (g.weighted h)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k ↦ (g.step k hh).2) (g.pending_bdd hh)


private lemma event_limit {F : ℕ → ℝ → ℝ} {f u b : ℝ → ℝ}
    (hc : ∀ k, Continuous (F k)) (hb : Continuous b)
    (hbound : ∀ k x, x ∈ Icc (0:ℝ) 1 → ‖F k x‖ ≤ b x)
    (hlim : ∀ x ∈ Icc (0:ℝ) 1, Tendsto (fun k ↦ F k x) atTop (𝓝 (f x)))
    (hv : ∀ h ∈ Icc (0:ℝ) 1, Tendsto (fun k ↦ g.firstEvent (F k) h) atTop (𝓝 (u h))) :
    EqOn u (g.firstEvent f) (Icc 0 1) ∧ ContinuousOn u (Icc 0 1) := by
  let G (k : ℕ) (x : ℝ) := exp (g.rate*x) * F k x
  let L (x : ℝ) := exp (g.rate*x) * f x
  let B (x : ℝ) := exp (g.rate*x) * b x
  have hB : Continuous B := by unfold B; fun_prop
  have hG (k) : Continuous (G k) := by unfold G; fun_prop
  have hL (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      Tendsto (fun k ↦ G k x) atTop (𝓝 (L x)) :=
    tendsto_const_nhds.mul (hlim x hx)
  have hle (k x) (hx : x ∈ Icc (0:ℝ) 1) : ‖G k x‖ ≤ B x := by
    unfold G B
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hbound k x hx) (exp_pos _).le
  have he : EqOn u (g.firstEvent f) (Icc 0 1) := by
    intro h hh
    have hsub : uIoc (0:ℝ) h ⊆ Icc 0 1 := by
      rw [uIoc_of_le hh.1]
      exact fun x hx ↦ ⟨hx.1.le,hx.2.trans hh.2⟩
    have ht := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (f := L)
      (F := G) B (Eventually.of_forall fun k ↦ (hG k).aestronglyMeasurable)
      (Eventually.of_forall fun k ↦ ae_of_all _ fun x hx ↦ hle k x (hsub hx))
      (hB.intervalIntegrable 0 h) (ae_of_all _ fun x hx ↦ hL x (hsub hx))
    have hl := hv h hh
    simp_rw [factor] at hl ⊢
    exact tendsto_nhds_unique hl (ht.const_mul _)
  refine ⟨he,ContinuousOn.congr ?_ he⟩
  have hi : IntegrableOn L (Icc 0 1) := by
    refine hB.integrableOn_Icc.mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ (hG k).aestronglyMeasurable) ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact hL x hx
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact le_of_tendsto (hL x hx).norm (Eventually.of_forall fun k ↦ hle k x hx)
  have hprim := intervalIntegral.continuousOn_primitive_interval
    (show IntegrableOn L (uIcc 0 1) by rwa [uIcc_of_le zero_le_one])
  rw [uIcc_of_le zero_le_one] at hprim
  rw [show g.firstEvent f = _ from funext (g.factor f)]
  exact (continuous_const.mul continuous_id').neg.rexp.continuousOn.mul hprim

private lemma response_limit {y : ℕ → ℝ} {z : ℝ} (w : ℝ)
    (h : Tendsto y atTop (𝓝 z)) :
    Tendsto (fun k ↦ g.response w (y k)) atTop (𝓝 (g.response w z)) :=
  ((g.response_continuous (continuous_const (y := w)) continuous_id').tendsto z).comp h

def aloneFlow (x : ℝ) := g.d + g.response 1 (g.X x)
def pendingFlow (x : ℝ) :=
  x*g.d + g.response x (g.weighted x) + max g.a (g.X x)

theorem alone_equation :
    EqOn g.X (g.firstEvent g.aloneFlow) (Icc 0 1) ∧ ContinuousOn g.X (Icc 0 1) := by
  refine g.event_limit g.post_cont
    (b := fun x ↦ g.d + g.response 1 ((g.d + g.firstMoment)*x))
    (continuous_const.add (g.response_continuous continuous_const
      (continuous_const.mul continuous_id'))) ?_ ?_ ?_
  · intro k x hx
    have h := (g.truncation_bounds k hx).1
    have hn : 0 ≤ g.post k x := add_nonneg g.drift ((mul_nonneg g.rate_nonneg h.1).trans
      (g.response_bounds zero_le_one h.1).1)
    rw [Real.norm_of_nonneg hn]
    exact add_le_add le_rfl (g.response_mono _ h.2)
  · exact fun x hx ↦ tendsto_const_nhds.add (g.response_limit _ (g.alone_limit hx))
  exact fun h hh ↦ (g.alone_limit hh).comp (tendsto_add_atTop_nat 1)

theorem pending_equation :
    EqOn g.weighted (g.firstEvent g.pendingFlow) (Icc 0 1) ∧
      ContinuousOn g.weighted (Icc 0 1) := by
  let M := g.d + g.firstMoment
  let U := g.a + 2*M
  refine g.event_limit g.pre_cont
    (b := fun x ↦ x*g.d + g.response x (U*x) + max g.a (M*x))
    (((continuous_id'.mul continuous_const).add (g.response_continuous continuous_id'
      (continuous_const.mul continuous_id'))).add
      (continuous_const.max (continuous_const.mul continuous_id'))) ?_ ?_ ?_
  · intro k x hx
    obtain ⟨ha,hp⟩ := g.truncation_bounds k hx
    have hn : 0 ≤ g.pre k x := add_nonneg (add_nonneg (mul_nonneg hx.1 g.drift)
      ((mul_nonneg g.rate_nonneg hp.1).trans (g.response_bounds hx.1 hp.1).1))
      (g.price.trans (le_max_left _ _))
    rw [Real.norm_of_nonneg hn]
    exact add_le_add (add_le_add le_rfl (g.response_mono _ hp.2)) (max_le_max le_rfl ha.2)
  · exact fun x hx ↦ (tendsto_const_nhds.add (g.response_limit x (g.pending_limit hx))).add
      (tendsto_const_nhds.max (g.alone_limit hx))
  exact fun h hh ↦ (g.pending_limit hh).comp (tendsto_add_atTop_nat 1)


private lemma equation_deriv {u f : ℝ → ℝ} (he : EqOn u (g.firstEvent f) (Icc 0 1))
    (hc : ContinuousOn f (Icc 0 1)) {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt u (f h - g.rate*u h) (Icc 0 1) h := by
  let F (x : ℝ) := f (projIcc (0:ℝ) 1 zero_le_one x)
  have hf : Continuous F := hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    (fun x ↦ (projIcc (0:ℝ) 1 zero_le_one x).property)
  have hu : EqOn u (g.firstEvent F) (Icc 0 1) := by
    intro y hy
    rw [he hy, firstEvent, firstEvent]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    have hx' : x ∈ Icc (0:ℝ) 1 :=
      (uIcc_of_le hy.1 ▸ hx : x ∈ Icc 0 y) |>.imp_right (fun h ↦ h.trans hy.2)
    simp [F, projIcc_of_mem _ hx']
  let A (x : ℝ) := exp (g.rate*x) * F x
  have ha : Continuous A := by unfold A; fun_prop
  have hd := intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 h)
    ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  have hp := (((hasDerivAt_id' h).const_mul g.rate).neg.exp).mul hd
  apply HasDerivWithinAt.congr _ (fun x hx ↦ (hu hx).trans (g.factor F x)) ((hu hh).trans
    (g.factor F h))
  convert hp.hasDerivWithinAt using 1
  rw [hu hh, factor]
  simp only [A, F, projIcc_of_mem _ hh, Pi.neg_apply, mul_one]
  rw [← mul_assoc (exp _) (exp _), ← exp_add, neg_add_cancel, exp_zero]
  ring

private lemma response_on {w y : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    (hy : ContinuousOn y (Icc 0 1)) :
    ContinuousOn (fun x ↦ g.response (w x) (y x)) (Icc 0 1) :=
  (g.response_continuous continuous_fst continuous_snd).comp_continuousOn (hw.prodMk hy)

theorem X_deriv {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt g.X (g.aloneFlow h - g.rate*g.X h) (Icc 0 1) h :=
  g.equation_deriv g.alone_equation.1
    (continuousOn_const.add (g.response_on continuousOn_const g.alone_equation.2)) hh

theorem weighted_deriv {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt g.weighted (g.pendingFlow h - g.rate*g.weighted h) (Icc 0 1) h :=
  g.equation_deriv g.pending_equation.1
    (((continuousOn_id.mul continuousOn_const).add
      (g.response_on continuousOn_id g.pending_equation.2)).add
      (continuousOn_const.sup g.alone_equation.2)) hh

theorem X_mono : MonotoneOn g.X (Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) g.alone_equation.2 ?_ ?_
  · rw [interior_Icc]
    intro x hx
    exact ((g.X_deriv (Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro x hx
  have h := Ioo_subset_Icc_self hx
  rw [((g.X_deriv h).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv, aloneFlow]
  exact sub_nonneg.mpr ((g.response_bounds zero_le_one (g.X_bounds h).1).1.trans
    (le_add_of_nonneg_left g.drift))

theorem X_zero : g.X 0 = 0 := by
  rw [g.alone_equation.1 (left_mem_Icc.mpr zero_le_one)]
  simp [firstEvent]

theorem weighted_zero : g.weighted 0 = 0 := by
  rw [g.pending_equation.1 (left_mem_Icc.mpr zero_le_one)]
  simp [firstEvent]

theorem Y_continuous : ContinuousOn g.Y (Icc 0 1) := by
  intro x hx
  by_cases he : x = 0
  · subst x
    have hd : HasDerivWithinAt g.weighted g.a (Icc 0 1) 0 := by
      simpa [pendingFlow, weighted_zero, X_zero, response, max_eq_left g.price]
        using g.weighted_deriv hx
    apply continuousWithinAt_sdiff_self.mp
    unfold ContinuousWithinAt
    rw [show g.Y 0 = g.a by simp [Y]]
    refine (hasDerivWithinAt_iff_tendsto_slope.mp hd).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hn : z ≠ 0 := hz.2
    rw [slope_def_field, weighted_zero]
    simp [Y, hn, weighted]
  have h : g.Y =ᶠ[𝓝 x] fun z ↦ g.weighted z / z := by
    filter_upwards [eventually_ne_nhds he] with z hz
    simp [Y, hz, weighted]
  exact ((g.pending_equation.2 x hx).div continuousWithinAt_id he).congr_of_eventuallyEq
    (h.filter_mono nhdsWithin_le_nhds) h.eq_of_nhds

theorem weighted_eq {h : ℝ} (hh : 0 < h) : g.weighted h = g.Y h * h := by
  rw [Y, ite_eq_right hh.ne', div_mul_cancel₀ _ hh.ne']
  rfl

theorem scale_response {x : ℝ} (hx : 0 ≤ x) (M : ℝ) :
    g.response x (M*x) = x*g.response 1 M := by
  rw [response, response, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun c ↦ by
    dsimp only
    rw [one_mul, mul_max_of_nonneg _ _ hx, mul_comm x M]

private def residual (h M : ℝ) :=
  h * (g.d + g.response 1 M - g.rate*M) + max g.a (g.X h)

-- A constant M above its residual at h gives a linear upper bound for
-- all shorter horizons. Compare with every observation budget separately.
private lemma pending_barrier {h M : ℝ} (hh : h ∈ Icc (0:ℝ) 1) (hM : 0 ≤ M)
    (hm : g.residual h M ≤ M) (k : ℕ) : g.pending k h ≤ M*h := by
  have hn : 0 ≤ g.d + g.response 1 M - g.rate*M :=
    sub_nonneg.mpr ((g.response_bounds zero_le_one hM).1.trans (le_add_of_nonneg_left g.drift))
  suffices ∀ u ∈ Icc (0:ℝ) h, g.pending k u ≤ M*u from this h (right_mem_Icc.mpr hh.1)
  induction k with
  | zero => exact fun u hu ↦ mul_nonneg hM hu.1
  | succ k ih =>
    intro u hu
    apply g.firstEvent_le_linear (g.pre_cont k) hu.1
    intro x hx
    have ht : x ≤ h := hx.2.trans hu.2
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,ht.trans hh.2⟩
    have ha : g.alone k x ≤ g.X h :=
      (show g.alone k x ≤ g.X x from le_ciSup (g.alone_bdd hx') k).trans (g.X_mono hx' hh ht)
    have hw := g.response_mono x (ih x ⟨hx.1,ht⟩)
    rw [g.scale_response hx.1] at hw
    unfold pre
    unfold residual at hm
    linarith only [hw, hm, max_le_max (le_refl g.a) ha, mul_le_mul_of_nonneg_right ht hn]

private lemma residual_ge {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) : g.Y h ≤ g.residual h (g.Y h) := by
  have hu := Ioo_subset_Icc_self hh
  have hy := (g.Y_bounds hu).1
  have hn : 0 ≤ g.residual h (g.Y h) :=
    add_nonneg (mul_nonneg hh.1.le (sub_nonneg.mpr
      ((g.response_bounds zero_le_one hy).1.trans (le_add_of_nonneg_left g.drift))))
      (g.price.trans (le_max_left _ _))
  by_contra! he
  have hc : Continuous (g.residual h) :=
    (continuous_const.mul ((continuous_const.add
      (g.response_continuous continuous_const continuous_id')).sub
        (continuous_const.mul continuous_id'))).add continuous_const
  have he' : ∀ᶠ M in 𝓝[<] (g.Y h), g.residual h M < M ∧ 0 < M :=
    ((hc.continuousAt.eventually_lt continuousAt_id he).and
      (lt_mem_nhds (hn.trans_lt he))).filter_mono nhdsWithin_le_nhds
  obtain ⟨M,⟨hm,hM⟩,hlt⟩ := (he'.and self_mem_nhdsWithin).exists
  have hle : g.weighted h ≤ M*h := ciSup_le (g.pending_barrier hu hM.le hm.le)
  rw [g.weighted_eq hh.1] at hle
  exact (mul_lt_mul_of_pos_right (show M < g.Y h from hlt) hh.1).not_ge hle

private lemma Y_deriv {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) :
    HasDerivAt g.Y ((g.residual h (g.Y h) - g.Y h) / h) h := by
  have hd := ((g.weighted_deriv (Ioo_subset_Icc_self hh)).hasDerivAt
    (Icc_mem_nhds hh.1 hh.2)).div (hasDerivAt_id' h) hh.1.ne'
  have he : g.Y =ᶠ[𝓝 h] fun t ↦ g.weighted t / t := by
    filter_upwards [eventually_ne_nhds hh.1.ne'] with t ht
    simp [Y, weighted, ht]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hd using 1
  rw [pendingFlow, g.weighted_eq hh.1, g.scale_response hh.1.le]
  unfold residual
  have := hh.1
  field_simp
  ring

theorem Y_mono : MonotoneOn g.Y (Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) g.Y_continuous ?_ ?_
  · rw [interior_Icc]
    exact fun _ hx ↦ (g.Y_deriv hx).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro x hx
  rw [(g.Y_deriv hx).deriv]
  exact div_nonneg (sub_nonneg.mpr (g.residual_ge hx)) hx.1.le

end ProphetSeparation.RunningGame

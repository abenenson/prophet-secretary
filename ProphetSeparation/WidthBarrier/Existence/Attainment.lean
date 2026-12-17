module

public import ProphetSeparation.WidthBarrier.Existence.Sure
import ProphetSeparation.WidthBarrier.Existence.Stream
import ProphetSeparation.WidthBarrier.Existence.Compact
import ProphetSeparation.WidthBarrier.Existence.Rank
import ProphetSeparation.SignCert.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Removing the temporary intensity cap

Rescale the clipped optimum to have unit gain at zero. The stream bound
forces a positive sure price, while a cheaper sure price tests the first
crossing. Together these inequalities give an absolute intensity bound.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open Real Set MeasureTheory
open SignCert (E F)

namespace Attainment
variable {M : ℝ}

/-- A trimmed optimizer with unit initial gain and a temporary mass bound. -/
structure Capped (M : ℝ) where
  g : RunningGame
  cap : ℝ
  rate : g.rate ≤ M
  hd : 0 < g.d
  ha : g.a ≤ cap
  marks : ∀ᵐ c ∂g.Λ, g.a < c ∧ c ≤ cap
  norm : streamGain g 0 = 1
  cheap : g.online / g.benchmark < 723/1000
  opt : ∀ f : RunningGame, f.rate ≤ M → 0 < f.benchmark →
    g.online / g.benchmark ≤ f.online / f.benchmark

theorem normalize (g : RunningGame) (hr : g.rate ≤ M) (hV : g.online = 1)
    (hb : 0 < g.benchmark) (hm : ∀ᵐ c ∂g.Λ, g.a < c ∧ c ≤ 1)
    (hop : ∀ f : RunningGame, f.rate ≤ M → 0 < f.benchmark →
      g.online / g.benchmark ≤ f.online / f.benchmark)
    (hc : g.online / g.benchmark < 723/1000) : Nonempty (Capped M) := by
  have ha := (sure_le_online g).trans_eq hV
  have hd : 0 < g.d := by
    linarith [benchmark_cap g ha (hm.mono fun _ h ↦ h.2), (div_lt_iff₀ hb).mp hc]
  have hg := hd.trans_le (drift_le_gain g 0)
  let k := (streamGain g 0)⁻¹
  have hk : 0 < k := inv_pos.mpr hg
  have he : (scaleGame g hk).online / (scaleGame g hk).benchmark = g.online / g.benchmark := by
    rw [scale_online, scale_benchmark, mul_div_mul_left _ _ hk.ne']
  refine ⟨⟨scaleGame g hk,k,(scale_rate g hk).le.trans hr,mul_pos hk hd,?_,?_,?_,
    he.trans_lt hc,fun f h h' ↦ he.trans_le (hop f h h')⟩⟩
  · exact mul_le_of_le_one_right hk.le ha
  · change ∀ᵐ c ∂g.Λ.map (fun x ↦ k*x), k*g.a < c ∧ c ≤ k
    apply (ae_map_iff (show Measurable (fun x : ℝ ↦ k*x) from
      measurable_const.mul measurable_id').aemeasurable measurableSet_Ioc).mpr
    exact hm.mono fun _ h ↦ ⟨mul_lt_mul_of_pos_left h.1 hk,mul_le_of_le_one_right hk.le h.2⟩
  · simpa [k,hg.ne'] using scale_gain g hk 0

variable (o : Capped M)

theorem Capped.positive : 0 < o.g.benchmark := Sure.benchmark_pos o.g o.hd

theorem Capped.mass : 0 < o.g.rate :=
  Sure.rate_pos o.g o.hd ((div_lt_iff₀ o.positive).mp o.cheap)

private theorem stream_floor : F o.g.rate 1 ≤ o.g.X 1 := by
  have hd (x : ℝ) (_ : x ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (F o.g.rate) (1 - o.g.rate * F o.g.rate x) (Icc 0 1) x := by
    rw [SignCert.mass_F, sub_sub_cancel]
    simpa only [F,pow_zero,one_mul] using
      (SignCert.deriv_M o.g.rate x 0).hasDerivWithinAt (s := Icc 0 1)
  apply scalar_le hd (fun x hx ↦ X_gain_deriv o.g hx)
    (by simp [F,SignCert.M,o.g.X_zero]) _ (right_mem_Icc.mpr zero_le_one)
  intro x hx h
  have h0 := (o.g.X_bounds (Ioo_subset_Icc_self hx)).1
  have hl := (le_abs_self _).trans (gain_lip o.g 0 (o.g.X x))
  rw [o.norm, zero_sub, abs_neg, abs_of_nonneg h0] at hl
  linarith [mul_lt_mul_of_pos_left h o.mass]

private theorem gap : 38 * o.g.X 1 < 1000 * o.g.a * E o.g.rate 1 := by
  have h := (div_lt_iff₀ o.positive).mp o.cheap
  rw [benchmark_above o.g (o.marks.mono fun _ ht ↦ ht.1)] at h
  have hX := (o.g.X_bounds (right_mem_Icc.mpr zero_le_one)).1
  rw [E, mul_one]
  linarith [stream_bound o.g o.hd,X_le_online o.g (right_mem_Icc.mpr zero_le_one)]

private theorem exp_bound {P : ℝ} (h : 38 < 1000 * E P 1) : P < 7/2 := by
  rw [E,mul_one,exp_neg,← div_eq_mul_inv,lt_div_iff₀ (exp_pos _)] at h
  have he : 1000 < 38 * exp (7/2) := by
    have ht := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 7/2) 7
    norm_num [Finset.sum_range_succ,Nat.factorial] at ht
    linarith
  exact exp_lt_exp.mp (by linarith)

theorem Capped.price_pos : 0 < o.g.a := by
  by_contra! hn
  have h := gap o
  rw [le_antisymm hn o.g.price] at h
  linarith [(o.g.X_bounds (right_mem_Icc.mpr zero_le_one)).1]

theorem Capped.crossing :
    ∃ A ∈ Ioc (0:ℝ) (724/1000), o.g.X A = o.g.a ∧ o.g.a = F o.g.rate A ∧
    1000 * F o.g.rate A ≤ 724 * E o.g.rate A ∧
    38 * F o.g.rate 1 ≤ 1000 * F o.g.rate A * E o.g.rate 1 := by
  have h := gap o
  have hm := o.marks.mono fun _ ht ↦ ht.1
  obtain ⟨A,hA,he,hu⟩ := Sure.crossing o.g o.hd o.price_pos hm o.cheap
    (fun f hr ↦ o.opt f (hr.trans_le o.rate))
  have hp := he.symm.trans (Crossing.alone o.g o.norm hm ⟨hA.1.le,by linarith [hA.2]⟩ he.le)
  refine ⟨A,hA,he,hp,hu,?_⟩
  rw [← hp]
  linarith [stream_floor o]

/-- The optimized intensity is bounded independently of the temporary cap. -/
theorem Capped.bounded : o.g.rate < 7/2 := by
  obtain ⟨A,hA,he,-⟩ := o.crossing
  have hh := o.g.X_mono (show A ∈ Icc (0:ℝ) 1 from ⟨hA.1.le,by linarith [hA.2]⟩)
    (right_mem_Icc.mpr zero_le_one) (by linarith [hA.2])
  apply exp_bound
  apply lt_of_mul_lt_mul_right _ o.price_pos.le
  linarith [gap o]

/-- An optimizer for one sufficiently large cap beats every game.
Compare to an optimizer under a common cap, which itself fits below
the original cap by the uniform bound. -/
theorem uncap (hM : 7/2 ≤ M) (other : ∀ N : ℝ, M ≤ N → Nonempty (Capped N)) :
    Nonempty Optimum := by
  obtain ⟨p⟩ := other M le_rfl
  have he : p.g.online / p.g.benchmark = c_running := by
    refine le_antisymm (c_running_isGLB.2 ?_) (c_running_le p.g p.positive)
    rintro _ ⟨g, hb, rfl⟩
    obtain ⟨q⟩ := other (max M g.rate) (le_max_left _ _)
    exact (p.opt q.g (q.bounded.le.trans hM) q.positive).trans (q.opt g (le_max_right _ _) hb)
  obtain ⟨A,hA,hx,hp,hu,hl⟩ := p.crossing
  exact ⟨⟨p.g,A,p.cap,p.positive,(div_eq_iff p.positive.ne').mp he,p.hd,p.ha,
    p.marks.mono fun _ h ↦ h.2,p.marks.mono fun _ h ↦ h.1,p.norm,⟨p.mass,p.bounded.le⟩,
    hA,hx,hp,hu,hl⟩⟩

end Attainment

/-- Attainment over all finite intensities. Choose the initial cap large
enough to include both the strict rank competitor and the uniform bound. -/
theorem optimum_exists : Nonempty Optimum := by
  obtain ⟨u,hb,hc⟩ := running_competitor
  apply Attainment.uncap (M := max (7/2) u.rate) (le_max_left _ _)
  intro N hN
  obtain ⟨g,hr,hV,hp,hm,hopt⟩ := capped_optimum N
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 7/2) ((le_max_left _ _).trans hN))
  exact Attainment.normalize g hr hV hp hm hopt
    ((hopt u ((le_max_right _ _).trans hN) hb).trans_lt hc)

end ProphetSeparation.WidthBarrier

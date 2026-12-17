module

public import ProphetSeparation.WidthBarrier.Existence.Crossings
import ProphetSeparation.WidthBarrier.Existence.Comparison
public import ProphetSeparation.WidthBarrier.Existence.Clip
import ProphetSeparation.WidthBarrier.Existence.Slopes
import ProphetSeparation.SignCert.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# One-sided price variation

For each horizon before the crossing lower the sure price to the stream
value at that horizon. The forcing difference in the pending equation is
constant up to that point and nonnegative afterwards.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open Real Set MeasureTheory Filter Topology
open SignCert (E F M)

namespace Sure
variable {u v t : ℝ} (g : RunningGame)
private theorem grow {f : ℝ → ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (hd : ∀ x ∈ Icc u v, ∃ d : ℝ, 0 ≤ d ∧ HasDerivWithinAt f d (Icc 0 1) x) :
    f u ≤ f v := by
  have hs := Icc_subset_Icc hu hv
  have hc : ContinuousOn f (Icc u v) := fun x hx ↦
    (hd x hx).choose_spec.2.continuousWithinAt.mono hs
  have hi (x) (hx : x ∈ interior (Icc u v)) :=
    (hd x (interior_subset hx)).choose_spec.2.hasDerivAt
      (mem_of_superset (mem_interior_iff_mem_nhds.mp hx) hs)
  exact monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    (fun x hx ↦ (hi x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).choose_spec.1.trans_eq (hi x hx).deriv.symm)
    (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv

private theorem one : g.weighted 1 = g.online := by
  rw [g.weighted_eq one_pos, mul_one]; rfl

/-- A split at a fixed horizon suffices for the empty-stream exclusion. -/
theorem split_bound (ht : t ∈ Icc (0:ℝ) 1) :
    t * g.a + (1 - t^2/2) * g.d ≤ g.online := by
  have h₁ : g.weighted 0 - (0*g.a + 0^2/2*g.d) ≤
      g.weighted t - (t*g.a + t^2/2*g.d) := by
    apply grow (f := fun x ↦ g.weighted x - (x*g.a + x^2/2*g.d)) le_rfl ht.1 ht.2
    intro x hx
    refine ⟨_,?_,(weighted_gain_deriv g (Icc_subset_Icc_right ht.2 hx)).sub
      ((((hasDerivAt_id' x).mul_const g.a).add
        ((((hasDerivAt_id' x).pow 2).div_const 2).mul_const g.d)).hasDerivWithinAt)⟩
    linarith [le_max_left g.a (g.X x),mul_le_mul_of_nonneg_left (drift_le_gain g (g.Y x)) hx.1]
  have h₂ : g.weighted t - t^2*g.d ≤ g.weighted 1 - 1^2*g.d := by
    apply grow (f := fun x ↦ g.weighted x - x^2*g.d) ht.1 ht.2 le_rfl
    intro x hx
    have hs := ht.1.trans hx.1
    refine ⟨_,?_,(weighted_gain_deriv g ⟨hs,hx.2⟩).sub
      ((((hasDerivAt_id' x).pow 2).mul_const g.d).hasDerivWithinAt)⟩
    norm_num
    linarith [le_max_right g.a (g.X x),mul_le_mul_of_nonneg_left (drift_le_gain g (g.Y x)) hs,
      alone_lowerSlope g 0 x le_rfl hs hx.2,g.X_zero]
  linarith [g.weighted_zero,one g]

theorem rate_pos (hd : 0 < g.d) (hr : g.online < 723/1000 * g.benchmark) : 0 < g.rate := by
  by_contra! he
  have hΛ : g.Λ = 0 := by
    have he' : g.Λ.real univ = 0 := le_antisymm he measureReal_nonneg
    exact Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp he')
  have hb : g.benchmark = g.d + g.a := by simp [RunningGame.benchmark, hΛ]
  rw [hb] at hr
  linarith [split_bound g (t := 0.723) (by constructor <;> norm_num)]

/-- Vary only the sure price. -/
def lower (b : ℝ) (hb : 0 ≤ b) : RunningGame := {g with a := b, price := hb}

variable {b : ℝ} (hb : 0 ≤ b)

private theorem same_X (h : ℝ) : (lower g b hb).X h = g.X h := by
  have he (k : ℕ) : (lower g b hb).alone k = g.alone k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      funext x
      rw [RunningGame.alone, RunningGame.alone, ih]
      rfl
  simp only [RunningGame.X,he]

private def loss (h : ℝ) :=
  exp (g.rate*h) * (g.weighted h - (lower g b hb).weighted h)

private theorem loss_deriv (ha : b ≤ g.a) (hx : t ∈ Icc (0:ℝ) 1) :
    ∃ d : ℝ, exp (g.rate*t) * (max g.a (g.X t) - max b (g.X t)) ≤ d ∧
      HasDerivWithinAt (loss g hb) d (Icc 0 1) t := by
  let f := lower g b hb
  have hy := (trajectories_mono f g ha (fun _ _ ↦ le_rfl) hx).2
  have hl := (neg_le_abs _).trans (gain_lip g (g.Y t) (f.Y t))
  rw [abs_of_nonneg (sub_nonneg.mpr hy)] at hl
  have he := weighted_gain_deriv f hx
  rw [show f.X t = g.X t from same_X g hb t] at he
  have he' := (((hasDerivAt_id' t).const_mul g.rate).exp.hasDerivWithinAt).mul
    ((weighted_gain_deriv g hx).sub he)
  refine ⟨_,?_,he'⟩
  rw [Pi.sub_apply,weighted_all g hx, weighted_all f hx,show f.a = b from rfl,
    show streamGain f = streamGain g from rfl]
  linarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg (exp_pos (g.rate*t)).le hx.1)]

private theorem loss_bound (ha : b ≤ g.a) (ht : t ∈ Icc (0:ℝ) 1) (hx : g.X t ≤ b) :
    exp (g.rate*t) * F g.rate t * (g.a-b) ≤
      exp g.rate * (g.online - (lower g b hb).online) := by
  let k := fun x ↦ exp (g.rate*x) * F g.rate x * (g.a-b)
  have hd (x) : HasDerivAt k (exp (g.rate*x) * (g.a-b)) x := by
    have hf : HasDerivAt (F g.rate) (E g.rate x) x := by
      simpa only [F,pow_zero,one_mul] using SignCert.deriv_M g.rate x 0
    convert ((((hasDerivAt_id' x).const_mul g.rate).exp.mul hf).mul_const (g.a-b)) using 1
    rw [mul_one, mul_assoc (exp _) g.rate, SignCert.mass_F]
    ring
  have hl : loss g hb 0 - k 0 ≤ loss g hb t - k t := by
    apply grow (f := fun x ↦ loss g hb x - k x) le_rfl ht.1 ht.2
    intro x hh
    have hi := Icc_subset_Icc_right ht.2 hh
    have hxb := (g.X_mono hi ht hh.2).trans hx
    obtain ⟨d,hd',h⟩ := loss_deriv g hb ha hi
    rw [max_eq_left (hxb.trans ha),max_eq_left hxb] at hd'
    exact ⟨_,sub_nonneg.mpr hd',h.sub (hd x).hasDerivWithinAt⟩
  have hr : loss g hb t ≤ loss g hb 1 := by
    apply grow (f := loss g hb) ht.1 ht.2 le_rfl
    intro x hh
    obtain ⟨d,hd',h⟩ := loss_deriv g hb ha (Icc_subset_Icc_left ht.1 hh)
    exact ⟨d,(mul_nonneg (exp_pos _).le (sub_nonneg.mpr (max_le_max ha le_rfl))).trans hd',h⟩
  have h0 : loss g hb 0 = 0 := by simp [loss, RunningGame.weighted_zero]
  have hk : k 0 = 0 := by simp [k,F,M]
  rw [h0,hk,sub_zero] at hl
  have h1 : loss g hb 1 = exp g.rate * (g.online - (lower g b hb).online) := by
    rw [loss,mul_one,one,one]
  exact (sub_nonneg.mp hl).trans (hr.trans_eq h1)

theorem benchmark_pos (hd : 0 < g.d) : 0 < g.benchmark :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hd g.price) (setIntegral_nonneg
    measurableSet_Ioi (fun _ _ ↦ sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg))))

/-- Decreasing the sure price tests the entire initial interval up to t. -/
private theorem test (hd : 0 < g.d) (hab : ∀ᵐ c ∂g.Λ, g.a < c)
    (hopt : ∀ f : RunningGame, f.rate = g.rate → 0 < f.benchmark →
      g.online / g.benchmark ≤ f.online / f.benchmark)
    (ht : t ∈ Icc (0:ℝ) 1) (hlt : g.X t < g.a) :
    exp (g.rate*t) * F g.rate t ≤ g.online / g.benchmark := by
  let f := lower g (g.X t) (g.X_bounds ht).1
  let ρ := g.online / g.benchmark
  have hb := benchmark_pos g hd
  have hfb := benchmark_pos f hd
  have hV : g.online = ρ*g.benchmark := (div_mul_cancel₀ _ hb.ne').symm
  have hR : g.benchmark - f.benchmark = (g.a - g.X t)*exp (-g.rate) := by
    rw [benchmark_above g hab,benchmark_above f (hab.mono fun _ hc ↦ hlt.trans hc)]
    change streamBench g + _ - (streamBench g + g.X t*exp (-g.rate)) = _
    ring
  have hdiff : g.online - f.online ≤ ρ*((g.a - g.X t)*exp (-g.rate)) := by
    rw [← hR, mul_sub, ← hV]
    exact sub_le_sub_left ((le_div_iff₀ hfb).mp (hopt f rfl hfb)) _
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hlt)
  refine (loss_bound g (g.X_bounds ht).1 hlt.le ht le_rfl).trans
    ((mul_le_mul_of_nonneg_left hdiff (exp_pos _).le).trans_eq ?_)
  rw [exp_neg]
  change _ = ρ * _
  field_simp

private theorem horizon {x : ℝ} (hp : 0 < g.rate) :
    x ≤ exp (g.rate*x) * F g.rate x := by
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm, SignCert.mass_F, E, mul_sub, mul_one, ← exp_add, add_neg_cancel, exp_zero]
  linarith [add_one_le_exp (g.rate*x)]

/-- The pre-crossing price tests pass to the first crossing by continuity. -/
theorem crossing (hd : 0 < g.d) (ha : 0 < g.a) (hab : ∀ᵐ c ∂g.Λ, g.a < c)
    (hr : g.online / g.benchmark < 723/1000)
    (hopt : ∀ f : RunningGame, f.rate = g.rate → 0 < f.benchmark →
      g.online / g.benchmark ≤ f.online / f.benchmark) :
    ∃ A ∈ Ioc (0:ℝ) (724/1000), g.X A = g.a ∧
      1000 * F g.rate A ≤ 724 * E g.rate A := by
  have hp := rate_pos g hd ((div_lt_iff₀ (benchmark_pos g hd)).mp hr)
  have hi {u} := test g hd hab hopt (t := u)
  have h₁ : g.a ≤ g.X 1 := by
    by_contra! h
    linarith [(horizon g hp).trans (hi (right_mem_Icc.mpr zero_le_one) h)]
  obtain ⟨A,hA,hX⟩ := intermediate_value_Icc zero_le_one g.alone_equation.2
    (show g.a ∈ Icc (g.X 0) (g.X 1) from ⟨by rw [g.X_zero]; exact ha.le,h₁⟩)
  have ha' : 0 < A := hA.1.lt_of_ne fun e ↦ by rw [← e,g.X_zero] at hX; exact ha.ne hX
  have hc : Continuous (fun t ↦ exp (g.rate*t) * F g.rate t) :=
    (continuous_const.mul continuous_id').rexp.mul (SignCert.cont_M _ 0)
  have hle : exp (g.rate*A) * F g.rate A ≤ g.online / g.benchmark := by
    apply le_of_tendsto (hc.continuousWithinAt (s := Iio A) (x := A)).tendsto
    filter_upwards [Ico_mem_nhdsLT ha'] with t ht
    apply hi (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hA.2) ht)
    linarith [alone_lowerSlope g t A ht.1 ht.2.le hA.2, mul_pos hd (sub_pos.mpr ht.2)]
  refine ⟨A, ⟨ha',by linarith [horizon g (x := A) hp]⟩,hX,?_⟩
  rw [E,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  linarith

end Sure

end ProphetSeparation.WidthBarrier

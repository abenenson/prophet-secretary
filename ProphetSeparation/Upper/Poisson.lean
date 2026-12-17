module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A sure offer and a homogeneous Poisson stream

`c_poisson` uses first-event Bellman recursion. The independent sure arrival is uniform
on the time interval. Each unit of rank contributes unit intensity, with a payoff
equal to the sure value plus the premium at that rank. Truncation counts both
kinds of observations and gives zero when the observation budget is exhausted.
-/

@[expose] public noncomputable section

namespace ProphetSeparation

open MeasureTheory Set Real

/-- Rank representation of one sure offer and a finite-intensity stream.
Only the open rank interval matters, so integrable singularities at zero are allowed. -/
structure RankStream where
  a : ℝ
  P : ℝ
  b : ℝ → ℝ
  price_nonneg : 0 ≤ a
  rate_nonneg : 0 ≤ P
  premium_nonneg : ∀ z ∈ Ioo 0 P, 0 ≤ b z
  sorted : AntitoneOn b (Ioo 0 P)
  finite : IntervalIntegrable b volume 0 P

namespace RankStream

variable (R : RankStream)

/-- Expected largest value, using the exponential density of the lowest rank. -/
def benchmark : ℝ := R.a + ∫ z in (0 : ℝ)..R.P, R.b z * exp (-z)

/-- Total rate of the best of the current scaled offer and continuation. -/
def response (w y : ℝ) : ℝ := ∫ z in (0 : ℝ)..R.P, max (w * (R.a + R.b z)) y

/-- First-event integration in remaining time. The exponential factor accounts
for no intervening points of the stream. -/
def firstEvent (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  exp (-(R.P * t)) * ∫ x in (0 : ℝ)..t, exp (R.P * x) * f x

/-- Online value with only the stream left, at most `k` observations. -/
def alone (R : RankStream) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | k + 1 => R.firstEvent fun x ↦ R.response 1 (R.alone k x)

/-- Time times online value while the sure offer is pending. When a stream
point arrives with `x` remaining, the sure offer survives with probability
`x / t`. If the sure offer arrives first, its time density is `1 / t`. -/
def pending (R : RankStream) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | k + 1 => R.firstEvent fun x ↦
      R.response x (R.pending k x) + max R.a (R.alone k x)

/-- Full online value at time horizon one. -/
def online : ℝ := ⨆ k : ℕ, R.pending k 1

end RankStream

/-- All one-sure-offer Poisson ratios with positive prophet benchmark. -/
def poissonRatios : Set ℝ :=
  {r | ∃ R : RankStream, 0 < R.benchmark ∧ R.online / R.benchmark = r}

/-- Worst-case one-sure-offer ratio in the homogeneous rank model. -/
def c_poisson : ℝ := sInf poissonRatios

namespace RankStream

variable (R : RankStream)

open Filter Topology

theorem offer_integrable :
    IntervalIntegrable (fun z ↦ R.a + R.b z) volume 0 R.P :=
  intervalIntegrable_const.add R.finite

theorem response_integrable (w y : ℝ) :
    IntervalIntegrable (fun z ↦ max (w * (R.a + R.b z)) y) volume 0 R.P := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le R.rate_nonneg]
  have h := (intervalIntegrable_iff_integrableOn_Icc_of_le R.rate_nonneg).mp
    (R.offer_integrable.const_mul w)
  have c := (intervalIntegrable_iff_integrableOn_Icc_of_le R.rate_nonneg).mp
    (intervalIntegrable_const (μ := volume) (c := y))
  exact Integrable.sup h c

/-- Continuity of the rank integral along continuous input paths, even for
unbounded integrable premiums. -/
theorem response_continuous {w y : ℝ → ℝ} (hw : Continuous w) (hy : Continuous y) :
    Continuous fun t ↦ R.response (w t) (y t) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  let W := |w t| + 1
  let Y := |y t| + 1
  refine intervalIntegral.continuousAt_of_dominated_interval
    (F := fun x z ↦ max (w x * (R.a + R.b z)) (y x)) ?_ ?_
    ((R.offer_integrable.abs.const_mul W).add (intervalIntegrable_const (c := Y))) ?_
  · rw [uIoc_of_le R.rate_nonneg]
    exact Eventually.of_forall fun x ↦ (R.response_integrable _ _).aestronglyMeasurable
  · have h₁ : ∀ᶠ x in 𝓝 t, |w x| < W :=
      hw.abs.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
    have h₂ : ∀ᶠ x in 𝓝 t, |y x| < Y :=
      hy.abs.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [h₁, h₂] with x hx hyx
    refine ae_of_all _ fun z _ ↦ ?_
    rw [Real.norm_eq_abs]
    rcases le_total (w x * (R.a + R.b z)) (y x) with h | h
    · rw [max_eq_right h]
      exact hyx.le.trans (le_add_of_nonneg_left
        (mul_nonneg ((abs_nonneg _).trans hx.le) (abs_nonneg _)))
    · rw [max_eq_left h, abs_mul]
      exact (mul_le_mul_of_nonneg_right hx.le (abs_nonneg _)).trans
        (le_add_of_nonneg_right ((abs_nonneg _).trans hyx.le))
  · exact ae_of_all _ fun z _ ↦
      ((hw.mul continuous_const).max hy).continuousAt

theorem firstEvent_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (R.firstEvent f) := by
  have h : Continuous fun x ↦ exp (R.P * x) * f x :=
    (continuous_const.mul continuous_id').rexp.mul hf
  exact (continuous_const.mul continuous_id').neg.rexp.mul
    (intervalIntegral.continuous_primitive (fun a b ↦ h.intervalIntegrable a b) 0)

theorem alone_continuous (k : ℕ) : Continuous (R.alone k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih => exact R.firstEvent_continuous (R.response_continuous continuous_const ih)

theorem pending_continuous (k : ℕ) : Continuous (R.pending k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact R.firstEvent_continuous ((R.response_continuous continuous_id' ih).add
      (continuous_const.max (R.alone_continuous k)))

/-- Integrating factor comparison. Right derivatives suffice at internal breakpoints. -/
theorem firstEvent_le {f g d : ℝ → ℝ} (hf : Continuous f)
    (hg : ContinuousOn g (Icc 0 1)) (h₀ : 0 ≤ g 0)
    (hd : ∀ x ∈ Ioo 0 1, HasDerivWithinAt g (d x) (Ioi x) x)
    (h : ∀ x ∈ Ioo 0 1, f x ≤ R.P * g x + d x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    R.firstEvent f t ≤ g t := by
  have hs : Ioo 0 t ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo le_rfl ht.2
  have hc : Continuous fun x ↦ exp (R.P * x) :=
    (continuous_const.mul continuous_id').rexp
  have hInt := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (g := fun x ↦ exp (R.P * x) * g x)
    (g' := fun x ↦ exp (R.P * x) * R.P * g x + exp (R.P * x) * d x)
    ht.1 (hc.continuousOn.mul (hg.mono (Icc_subset_Icc le_rfl ht.2)))
    (fun x hx ↦ by
      have he : HasDerivAt (fun z ↦ R.P * z) R.P x := by
        simpa using (hasDerivAt_id' x).const_mul R.P
      exact he.exp.hasDerivWithinAt.mul (hd x (hs hx)))
    ((hc.mul hf).integrableOn_Icc) (fun x hx ↦ by
      simpa only [Pi.mul_apply, mul_add, ← mul_assoc] using
        mul_le_mul_of_nonneg_left (h x (hs hx)) (exp_pos (R.P * x)).le)
  unfold firstEvent
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  exact hInt.trans (sub_le_self _ (mul_nonneg (exp_pos _).le h₀))

theorem response_mono (w : ℝ) {x y : ℝ} (h : x ≤ y) :
    R.response w x ≤ R.response w y :=
  intervalIntegral.integral_mono_on R.rate_nonneg (R.response_integrable _ _)
    (R.response_integrable _ _) fun _ _ ↦ max_le_max le_rfl h

/-- A pair of nonnegative supersolutions controls every observation budget. -/
theorem truncation_le {A Y dA dY : ℝ → ℝ}
    (ca : ContinuousOn A (Icc 0 1)) (cy : ContinuousOn Y (Icc 0 1))
    (na : ∀ t ∈ Icc 0 1, 0 ≤ A t) (ny : ∀ t ∈ Icc 0 1, 0 ≤ Y t)
    (da : ∀ t ∈ Ioo 0 1, HasDerivWithinAt A (dA t) (Ioi t) t)
    (dy : ∀ t ∈ Ioo 0 1, HasDerivWithinAt Y (dY t) (Ioi t) t)
    (ha : ∀ t ∈ Ioo 0 1, R.response 1 (A t) ≤ R.P * A t + dA t)
    (hy : ∀ t ∈ Ioo 0 1, R.response t (Y t) + max R.a (A t) ≤ R.P * Y t + dY t)
    (k : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    R.alone k t ≤ A t ∧ R.pending k t ≤ Y t := by
  induction k generalizing t with
  | zero => exact ⟨na t ht, ny t ht⟩
  | succ k ih =>
    constructor
    · refine R.firstEvent_le (R.response_continuous continuous_const (R.alone_continuous k))
        ca (na 0 (left_mem_Icc.mpr zero_le_one)) da ?_ ht
      intro x hx
      exact (R.response_mono _ (ih x (Ioo_subset_Icc_self hx)).1).trans (ha x hx)
    · refine R.firstEvent_le ((R.response_continuous continuous_id' (R.pending_continuous k)).add
        (continuous_const.max (R.alone_continuous k))) cy
        (ny 0 (left_mem_Icc.mpr zero_le_one)) dy ?_ ht
      intro x hx
      obtain ⟨ha', hy'⟩ := ih x (Ioo_subset_Icc_self hx)
      exact (add_le_add (R.response_mono _ hy') (max_le_max le_rfl ha')).trans (hy x hx)

/-- Total stream payoff intensity. -/
def intensity : ℝ := ∫ z in (0 : ℝ)..R.P, R.a + R.b z

theorem intensity_nonneg : 0 ≤ R.intensity := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo R.rate_nonneg
    (intervalIntegrable_const (c := (0 : ℝ))) R.offer_integrable
    (fun z hz ↦ add_nonneg R.price_nonneg (R.premium_nonneg z hz))
  simpa [intensity] using h

theorem response_le {w y : ℝ} (hw : w ≤ 1) (hy : 0 ≤ y) :
    R.response w y ≤ R.P * y + R.intensity := by
  have c : IntervalIntegrable (fun _ ↦ y) volume 0 R.P := intervalIntegrable_const
  have h := intervalIntegral.integral_mono_on_of_le_Ioo R.rate_nonneg
    (R.response_integrable w y) (c.add R.offer_integrable) (fun z hz ↦ by
      have hn := add_nonneg R.price_nonneg (R.premium_nonneg z hz)
      exact max_le ((mul_le_of_le_one_left hn hw).trans (le_add_of_nonneg_left hy))
        (le_add_of_nonneg_right hn))
  rwa [intervalIntegral.integral_add c R.offer_integrable, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at h

/-- A uniform bound on truncations. The linear supersolutions work also at rate zero. -/
theorem pending_bdd : BddAbove (range fun k ↦ R.pending k 1) := by
  let M := R.intensity
  let L := M + (R.a + M)
  have hm : 0 ≤ M := R.intensity_nonneg
  have hl : 0 ≤ L := add_nonneg hm (add_nonneg R.price_nonneg hm)
  have hd (c : ℝ) (t : ℝ) (_ : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivWithinAt (fun x ↦ c * x) c (Ioi t) t := by
    simpa using ((hasDerivAt_id' t).const_mul c).hasDerivWithinAt (s := Ioi t)
  refine ⟨L * 1, ?_⟩
  rintro _ ⟨k, rfl⟩
  refine (R.truncation_le (A := fun x ↦ M * x) (Y := fun x ↦ L * x)
    (dA := fun _ ↦ M) (dY := fun _ ↦ L)
    (continuous_const.mul continuous_id').continuousOn
    (continuous_const.mul continuous_id').continuousOn (fun _ ht ↦ mul_nonneg hm ht.1)
    (fun _ ht ↦ mul_nonneg hl ht.1) (hd M) (hd L) ?_ ?_ k 1 (right_mem_Icc.mpr zero_le_one)).2
  · exact fun _ ht ↦ R.response_le le_rfl (mul_nonneg hm ht.1.le)
  · intro t ht
    have hx : max R.a (M * t) ≤ R.a + M := max_le (le_add_of_nonneg_right hm)
      ((mul_le_of_le_one_right hm ht.2.le).trans (le_add_of_nonneg_left R.price_nonneg))
    exact (add_le_add (R.response_le ht.2.le (mul_nonneg hl ht.1.le)) hx).trans
      (add_assoc _ _ _).le

theorem online_nonneg : 0 ≤ R.online :=
  le_ciSup R.pending_bdd 0

theorem online_le {c : ℝ} (h : ∀ k, R.pending k 1 ≤ c) : R.online ≤ c :=
  ciSup_le h

end RankStream

theorem poissonRatios_bddBelow : BddBelow poissonRatios := by
  refine ⟨0, ?_⟩
  rintro _ ⟨R, hp, rfl⟩
  exact div_nonneg R.online_nonneg hp.le

theorem poissonRatios_nonempty : poissonRatios.Nonempty := by
  let R : RankStream := ⟨1, 0, fun _ ↦ 0, zero_le_one, le_rfl, fun _ _ ↦ le_rfl,
    fun _ _ _ _ _ ↦ le_rfl, intervalIntegrable_const⟩
  exact ⟨_, R, by simp [RankStream.benchmark, R], rfl⟩

/-- Any positive-benchmark rank stream gives an upper bound on the infimum. -/
theorem c_poisson_le (R : RankStream) (hp : 0 < R.benchmark) :
    c_poisson ≤ R.online / R.benchmark :=
  csInf_le poissonRatios_bddBelow ⟨R, hp, rfl⟩

/-- Transfer a performance guarantee to the one-sure-offer constant. -/
theorem le_c_poisson {c : ℝ}
    (h : ∀ R : RankStream, 0 < R.benchmark → c * R.benchmark ≤ R.online) :
    c ≤ c_poisson := by
  apply le_csInf poissonRatios_nonempty
  rintro _ ⟨R, hp, rfl⟩
  exact (le_div_iff₀ hp).mpr (h R hp)

end ProphetSeparation

module

public import ProphetSeparation.WidthBarrier.Hybrid
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Disagreement near and far from a threshold

Fix a current label, mark, time and reference status. The sign of a change
is then fixed. The near estimate uses a centered count and the hidden matching
bound. The far estimate uses a fourth moment. The strip integral combines
them using the lower slope of a threshold curve.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open MeasureTheory Finset
variable {n k S : ℕ}

def changeSign (b : Bool) := 1 - 2 * asReal b

/-- On a fixed reference decision, the signed change equals the survival
and disagreement indicator times a fixed sign. -/
theorem change_eq_disagreement (C : Controller n k S) (free : Option (Fin n))
    (π : TimedPolicy n) (j : Fin n) (z : Sample n) (b : Bool)
    (h : π (history (z.1 j) z.2 z.1) j (z.1 j) (z.2 j) = b) :
    changeAt C free π j z = (1 - 2 * asReal b) * disagreement C free j b z.1 z.2 := by
  simp only [changeAt, h, disagreement, asReal]
  cases b <;> cases (C.state free (history (z.1 j) z.2 z.1)).isSome <;>
    cases C.policy free (history (z.1 j) z.2 z.1) j (z.1 j) (z.2 j) <;> norm_num

/-- The performance term when the reference takes values strictly above τ,
with conditional value F after rejection and disagreement indicator f. -/
def gain (x τ F f : ℝ) := changeSign (decide (τ < x)) * f * (x - F)

theorem change_mul_eq_gain (C : Controller n k S) (free : Option (Fin n))
    (π : TimedPolicy n) (j : Fin n) (z : Sample n) (τ F : ℝ)
    (h : π (history (z.1 j) z.2 z.1) j (z.1 j) (z.2 j) = decide (τ < z.2 j)) :
    changeAt C free π j z * (z.2 j - F) =
      gain (z.2 j) τ F (disagreement C free j (decide (τ < z.2 j)) z.1 z.2) := by
  rw [change_eq_disagreement C free π j z _ h]
  rfl

private lemma gain_split (x τ F f : ℝ) :
    gain x τ F f = -|x-τ| * f - changeSign (decide (τ < x)) * (f * (F-τ)) := by
  by_cases h : τ < x
  · simp [gain, changeSign, asReal, h, abs_of_pos (sub_pos.mpr h)]
    ring
  simp [gain, changeSign, asReal, h, abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))]
  ring

private lemma changeSign_abs (b : Bool) : |changeSign b| = 1 := by
  cases b <;> norm_num [changeSign,asReal]


section Estimate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {x τ a B : ℝ} {F f r e : Ω → ℝ}

/-- Near a threshold, the error is the sum of the centered count charge
multiplied by the first difference and the absolute remainder. -/
theorem near_estimate (hf : ∀ᵐ z ∂μ, f z ∈ Set.Icc (0:ℝ) 1)
    (hm : AEStronglyMeasurable f μ)
    (hF : ∀ᵐ z ∂μ, F z - τ = a * r z + e z)
    (hr : Integrable r μ) (he : Integrable e μ)
    (hB : |∫ z, f z * r z ∂μ| ≤ B)
    (hi : Integrable (fun z ↦ gain x τ (F z) (f z)) μ) :
    (∫ z, gain x τ (F z) (f z) ∂μ) ≤ |a| * B + ∫ z, |e z| ∂μ := by
  let d := changeSign (decide (τ < x))
  have hd : |d| = 1 := changeSign_abs _
  have hfr := hr.bdd_mul hm (c := 1) (hf.mono fun z hz ↦ by
    rw [Real.norm_of_nonneg hz.1]; exact hz.2)
  calc
    _ ≤ ∫ z, (-d*a) * (f z*r z) + |e z| ∂μ := by
      refine integral_mono_ae hi ((hfr.const_mul _).add he.abs) ?_
      filter_upwards [hf,hF] with z hz hz'
      rw [gain_split, hz']
      have hb : -(d * f z * e z) ≤ |e z| := by
        apply (neg_le_abs _).trans
        rw [abs_mul, abs_mul, hd, one_mul, abs_of_nonneg hz.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hz.2
      change -|x-τ| * f z - d * _ ≤ _
      linarith [mul_nonneg (abs_nonneg (x-τ)) hz.1]
    _ ≤ _ := by
      rw [integral_add (hfr.const_mul _) he.abs, integral_const_mul]
      refine add_le_add ((le_abs_self _).trans ?_) le_rfl
      rw [abs_mul, abs_mul, abs_neg, hd, one_mul]
      exact mul_le_mul_of_nonneg_left hB (abs_nonneg _)

private lemma far_point (F f : ℝ) (hf : f ∈ Set.Icc (0:ℝ) 1) (hg : 0 < |x-τ|) :
    gain x τ F f ≤ |F-τ|^4 / |x-τ|^3 := by
  rw [gain_split]
  have h := neg_le_abs (changeSign (decide (τ < x)) * (f * (F-τ)))
  rw [abs_mul, changeSign_abs, one_mul, abs_mul, abs_of_nonneg hf.1] at h
  by_cases e : |F-τ| ≤ |x-τ|
  · have hu := mul_le_mul_of_nonneg_left e hf.1
    exact le_trans (by linarith : -|x-τ| * f - _ ≤ 0) (by positivity)
  have he := le_of_not_ge e
  have hb : |F-τ| ≤ |F-τ|^4 / |x-τ|^3 := by
    rw [le_div_iff₀ (by positivity), pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg.le he 3) (abs_nonneg _)
  linarith [mul_le_of_le_one_left (abs_nonneg (F-τ)) hf.2, mul_nonneg hg.le hf.1]

/-- At nonzero distance the fourth moment pays an inverse-cubic cost. -/
theorem far_estimate (hf : ∀ᵐ z ∂μ, f z ∈ Set.Icc (0:ℝ) 1) (hg : 0 < |x-τ|)
    (hm : Integrable (fun z ↦ |F z-τ|^4) μ) (hB : (∫ z, |F z-τ|^4 ∂μ) ≤ B)
    (hi : Integrable (fun z ↦ gain x τ (F z) (f z)) μ) :
    (∫ z, gain x τ (F z) (f z) ∂μ) ≤ B / |x-τ|^3 := by
  refine (integral_mono_ae hi (hm.div_const (|x-τ|^3))
    (hf.mono fun z h ↦ far_point _ _ h hg)).trans ?_
  rw [integral_div]
  exact div_le_div_of_nonneg_right hB (by positivity)

end Estimate

section Strips

variable {τ : ℝ → ℝ} {l ρ a b : ℝ}

/-- Lower slope of a threshold as a function of remaining time. -/
def lowerSlope (f : ℝ → ℝ) (l : ℝ) :=
  ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → l * (v-u) ≤ f v - f u

private abbrev unitLaw := volume.restrict (Set.Ioc (0:ℝ) 1)

private instance : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw, Real.volume_Ioc]⟩

private def band (τ : ℝ → ℝ) (x r : ℝ) := {t | |x - τ (1-t)| ≤ r}

private lemma band_meas (hm : Measurable τ) (x r : ℝ) :
    MeasurableSet (band τ x r) :=
  measurableSet_le (by fun_prop) measurable_const

private lemma band_mass (hl : 0 < l) (hs : lowerSlope τ l)
    (x : ℝ) {r : ℝ} (hr : 0 ≤ r) : unitLaw.real (band τ x r) ≤ 2*r/l := by
  let A := band τ x r ∩ Set.Ioc 0 1
  have aux (u : ℝ) (hu : u ∈ A) (v : ℝ) (hv : v ∈ A) (h : u ≤ v) :
      v-u ≤ 2*r/l := by
    have h' := hs (1-v) (1-u) (by linarith [hv.2.2]) (by linarith) (by linarith [hu.2.1])
    rw [le_div_iff₀ hl]
    have h1 : |x-τ (1-u)| ≤ r := hu.1
    have h2 : |x-τ (1-v)| ≤ r := hv.1
    linarith [(abs_le.mp h1).1,(abs_le.mp h2).2]
  have he : Metric.ediam A ≤ ENNReal.ofReal (2*r/l) := by
    apply Metric.ediam_le_of_forall_dist_le
    intro u hu v hv
    rw [Real.dist_eq, abs_sub_le_iff]
    rcases le_total u v with h | h
    · exact ⟨by linarith [aux _ hu _ hv h],aux _ hu _ hv h⟩
    exact ⟨aux _ hv _ hu h,by linarith [aux _ hv _ hu h]⟩
  rw [Measure.real, unitLaw, Measure.restrict_apply' measurableSet_Ioc]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((Real.volume_le_diam A).trans he)

private lemma gap_cap (hl : 0 < l) (hs : lowerSlope τ l) (x : ℝ) (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ᵐ t ∂unitLaw, |x-τ (1-t)| < 2^N * ρ := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt
    (max |x-τ 0| |x-τ 1| / ρ) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ hρ, max_lt_iff] at hN
  refine ⟨N,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' := ht.1.le
  have ht'' := ht.2
  have hu := hs 0 (1-t) le_rfl (by linarith) (by linarith)
  have hv := hs (1-t) 1 (by linarith) (by linarith) le_rfl
  rw [abs_lt]
  constructor <;> nlinarith [(abs_lt.mp hN.1).2, (abs_lt.mp hN.2).1]


private lemma weighted_band (hl : 0 < l) (hs : lowerSlope τ l)
    (hm : Measurable τ) (x : ℝ) (hρ : 0 < ρ) (hb : 0 ≤ b) (i : ℕ) :
    (∫ t, (band τ x (2^(i+1)*ρ)).indicator (fun _ ↦ b/(2^i*ρ)^3) t ∂unitLaw) ≤
      (1/2)^i * (4*b/(l*ρ^2)) := by
  rw [integral_indicator_const _ (band_meas hm _ _), smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (band_mass hl hs x (by positivity))
    (by positivity)).trans ?_
  calc
    _ = ((1/2 : ℝ)^i)^2 * (4*b/(l*ρ^2)) := by
      rw [pow_succ, div_pow]
      field_simp
      ring
    _ ≤ _ := by
      rw [sq]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

/-- Integrate one mark at one sure status, allowing a subprobability weight
already included in f. Each dyadic band has length at most twice its radius
divided by the lower slope. -/
theorem strip_integral (hl : 0 < l) (hs : lowerSlope τ l)
    (hm : Measurable τ) (x : ℝ) (hρ : 0 < ρ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f : ℝ → ℝ} (hi : IntegrableOn f (Set.Ioc 0 1))
    (h : ∀ᵐ t ∂volume.restrict (Set.Ioc (0:ℝ) 1), f t ≤ a ∧
      (0 < |x-τ (1-t)| → f t ≤ b / |x-τ (1-t)|^3)) :
    (∫ t in Set.Ioc (0:ℝ) 1, f t) ≤ (2*ρ/l)*a + 8*b/(l*ρ^2) := by
  obtain ⟨N,hN⟩ := gap_cap hl hs x hρ
  let F := (band τ x ρ).indicator fun _ ↦ a
  let G (i : ℕ) := (band τ x (2^(i+1)*ρ)).indicator fun _ ↦ b/(2^i*ρ)^3
  have hF : Integrable F unitLaw := (integrable_const _).indicator (band_meas hm _ _)
  have hG (i) : Integrable (G i) unitLaw := (integrable_const _).indicator (band_meas hm _ _)
  have hpos (i : ℕ) (t : ℝ) : 0 ≤ G i t :=
    Set.indicator_nonneg (fun _ _ ↦ by positivity) _
  calc
    _ ≤ ∫ t, F t + ∑ i ∈ range N, G i t ∂unitLaw := by
      refine integral_mono_ae hi (hF.add (integrable_finsetSum _ fun i _ ↦ hG i)) ?_
      filter_upwards [h,hN] with t ht ht'
      by_cases e : t ∈ band τ x ρ
      · have he : F t = a := Set.indicator_of_mem e _
        exact ht.1.trans (le_add_of_le_of_nonneg (by rw [he]) (sum_nonneg fun i _ ↦ hpos i t))
      have he : ρ < |x-τ (1-t)| := lt_of_not_ge e
      obtain ⟨i,h1,h2⟩ := exists_nat_pow_near
        ((one_le_div hρ).mpr he.le) (by norm_num : (1:ℝ) < 2)
      rw [le_div_iff₀ hρ] at h1
      rw [div_lt_iff₀ hρ] at h2
      have hiN : i < N := by
        by_contra! hn
        exact ht'.not_ge ((mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) hρ.le).trans h1)
      change f t ≤ F t + _
      unfold F
      rw [Set.indicator_of_notMem e, zero_add]
      refine le_trans ?_ (single_le_sum (f := fun i ↦ G i t)
        (fun i _ ↦ hpos i t) (mem_range.mpr hiN))
      unfold G
      rw [Set.indicator_of_mem (show t ∈ band τ x (2^(i+1)*ρ) from h2.le)]
      exact (ht.2 (hρ.trans he)).trans
        (div_le_div_of_nonneg_left hb (by positivity) (pow_le_pow_left₀ (by positivity) h1 _))
    _ ≤ _ := by
      rw [integral_add hF (integrable_finsetSum _ fun i _ ↦ hG i),
        integral_finsetSum _ (fun i _ ↦ hG i)]
      refine add_le_add ?_ ?_
      · unfold F
        rw [integral_indicator_const _ (band_meas hm _ _), smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (band_mass hl hs _ hρ.le) ha
      refine (sum_le_sum fun i _ ↦ weighted_band hl hs hm x hρ hb i).trans ?_
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (sum_geometric_two_le N)
        (by positivity)).trans_eq (by ring)

end Strips

/-- A uniform fixed-seed improvement bound survives averaging over a seed
that can also change the designation. -/
theorem seed_improvement {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (family : Ω → Controller n k S)
    (I : General.Instance n) (free : Option (Fin n)) (π : TimedPolicy n)
    (hi : Integrable (fun ω ↦ (family ω).reward I free) μ) {u : ℝ}
    (h : ∀ ω, (family ω).reward I free - timedReward I π ≤ u) :
    seedReward μ family I free - timedReward I π ≤ u := by
  obtain ⟨ω,hω⟩ := seed_dominated I free μ family hi
  exact (sub_le_sub_right hω _).trans (h ω)

end ProphetSeparation.WidthBarrier

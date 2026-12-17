module

public import ProphetSeparation.WidthBarrier.Rounding
import ProphetSeparation.Dyadic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The finite prophet

The ordinary maximum, including the sure price, has the base distribution.
An upgrade replaces this maximum by the prize. Compute the distribution
below the prize directly from the independent offer laws.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open MeasureTheory Finset Real
open Set (Ioi Iic Ioo)
variable {n m N : ℕ} (G : BaseGame) (D : Pools n m N)


private lemma best_cdf (I : General.Instance n) (s : Fin n) (x : ℝ) :
    (Measure.pi I.law).real {z | best z ≤ x} = ∏ i, (I.law i).real (Iic x) := by
  have he : {z : Draw n | best z ≤ x} = Set.univ.pi (fun _ ↦ Iic x) := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_pi,Set.mem_univ,forall_true_left,Set.mem_Iic]
    refine ⟨fun h i ↦ (General.le_best z i).trans h,fun h ↦ ?_⟩
    rw [best,dite_eq_left (show (univ : Finset (Fin n)).Nonempty from ⟨s,mem_univ _⟩)]
    exact sup'_le _ _ fun i _ ↦ h i
  simp only [he,Measure.real,Measure.pi_pi,ENNReal.toReal_prod]

private lemma offer_cdf (hN : 0 < N) {x : ℝ} (hx : 0 ≤ x) (hb : x < prize G N)
    (i : Fin n) (hi : i ≠ D.s) :
    (offerLaw G D i).real (Iic x) =
      (if i ∈ D.R then 1 else 1 - prizeChance N) *
        exp (-(intensity G D i).real (Ioi x)) := by
  rw [Measure.real, offerLaw, ite_eq_right hi]
  by_cases h : i ∈ D.R
  · simp [le_of_lt (exp_pos _), h, maximumLaw_cdf _ (intensity_positive G D i) hx]
  have he : prize G N ∉ Iic x := not_le.mpr hb
  simp [le_of_lt (exp_pos _), h, upgrade, maximumLaw_cdf _ (intensity_positive G D i) hx,
    Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_notMem he,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (prizeChance_mem hN).2)]

/-- Probability of no background upgrades. -/
def noPrize (N : ℕ) := (1 - prizeChance N)^N

theorem unrounded_cdf (hm : 0 < m) (hN : 0 < N) (hb : G.cap < prize G N)
    {x : ℝ} (hx : G.g.a ≤ x) (hx' : x < prize G N) :
    (Measure.pi (unrounded G D hN hb).law).real {z | best z ≤ x} =
      noPrize N * exp (-G.g.Λ.real (Ioi x)) := by
  rw [best_cdf _ D.s, ← mul_prod_erase _ _ (mem_univ D.s)]
  have hs : ((unrounded G D hN hb).law D.s).real (Iic x) = 1 := by
    simp [unrounded,offerLaw,Measure.real,Measure.dirac_apply_of_mem (show G.g.a ∈ Iic x from hx)]
  rw [hs,one_mul]
  simp only [unrounded]
  rw [prod_congr (s₁ := univ.erase D.s) rfl (fun i hi ↦ offer_cdf G D hN (G.g.price.trans hx) hx' i
    (mem_erase.mp hi).1),prod_mul_distrib, ← exp_sum, sum_neg_distrib,
    total_intensity_on G D _ hm hN]
  congr 1
  rw [← D.cover, prod_union D.apart]
  rw [prod_congr rfl (fun i hi ↦ ite_eq_left (show i ∈ D.R from hi)),
    prod_congr (s₁ := D.Z) rfl (fun i hi ↦ ite_eq_right (disjoint_right.mp D.apart hi))]
  simp [D.cardZ,noPrize]

private def streamTail (x : ℝ) := 1 - exp (-G.g.Λ.real (Ioi x))

private lemma streamTail_zero {x : ℝ} (hx : G.cap ≤ x) : streamTail G x = 0 := by
  have he : G.g.Λ (Ioi x) = 0 := by
    have ht : ∀ᵐ c ∂G.g.Λ, c ≤ x := G.marks_le.mono fun _ hc ↦ hc.trans hx
    simpa [ae_iff,Set.Ioi] using ht
  simp [streamTail, Measure.real,he]

private lemma unrounded_tail (hm : 0 < m) (hN : 0 < N) (hb : G.cap < prize G N)
    {x : ℝ} (hx : 0 < x) (hne : x ≠ G.g.a) :
    (Measure.pi (unrounded G D hN hb).law).real {z | x < best z} =
      (1-noPrize N) * (Ioo 0 (prize G N)).indicator 1 x +
        noPrize N * ((Ioo 0 G.g.a).indicator 1 x + (Ioi G.g.a).indicator (streamTail G) x) := by
  let I := unrounded G D hN hb
  by_cases h : x < prize G N
  · have hc : {z : Draw n | x < best z} = {z : Draw n | best z ≤ x}ᶜ := by ext; simp
    rw [hc,measureReal_compl (measurableSet_le General.best_continuous.measurable measurable_const),
      probReal_univ]
    rcases lt_or_gt_of_ne hne with ha | ha
    · have hz : (Measure.pi I.law).real {z | best z ≤ x} = 0 := by
        rw [best_cdf _ D.s]
        apply prod_eq_zero (mem_univ D.s)
        simp [I,unrounded,offerLaw,Measure.real,not_le.mpr ha]
      rw [hz]
      simp [hx,h,ha,not_lt.mpr ha.le]
    rw [unrounded_cdf G D hm hN hb ha.le h]
    simp [hx,h,ha,not_lt.mpr ha.le,streamTail]
    ring
  have he : ∀ᵐ z ∂Measure.pi I.law, best z ≤ x := by
    have hu : ∀ᵐ z ∂Measure.pi I.law, ∀ i, z i ∈ Set.Icc 0 (prize G N) :=
      ae_all_iff.mpr fun i ↦ (measurePreserving_eval I.law i).quasiMeasurePreserving.ae
        (offerLaw_range G D hb i)
    filter_upwards [hu] with z hz
    unfold best
    split
    · exact sup'_le _ _ fun i _ ↦ (hz i).2.trans (le_of_not_gt h)
    exact hx.le
  have hz : (Measure.pi I.law) {z | x < best z} = 0 := by simpa [ae_iff] using he
  have ha := hb.trans_le (le_of_not_gt h)
  have ht := G.sure_le.trans_lt ha
  simp [I] at hz
  simp [Measure.real,hz,h,ht,not_lt.mpr ht.le,streamTail_zero G ha.le]


private lemma price_strip (b : ℝ) (hb : 0 ≤ b) :
    IntegrableOn ((Ioo 0 b).indicator (1 : ℝ → ℝ)) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), (Ioo 0 b).indicator (1 : ℝ → ℝ) x) = b := by
  refine ⟨Integrable.integrableOn ((integrable_indicator_iff measurableSet_Ioo).mpr
    (integrableOn_const (by simp : volume (Ioo 0 b) ≠ ⊤))),?_⟩
  rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self]
  simp [volume_real_Ioo,hb]

theorem unrounded_prophet (hm : 0 < m) (hN : 0 < N) (hb : G.cap < prize G N) :
    General.prophet (unrounded G D hN hb) =
      (1-noPrize N)*prize G N + noPrize N*(G.g.benchmark-G.g.d) := by
  let I := unrounded G D hN hb
  obtain ⟨hi,ei⟩ := price_strip _ G.g.price
  obtain ⟨hj,ej⟩ := price_strip _ ((cap_nonneg G).trans hb.le)
  have hT : IntegrableOn ((Ioi G.g.a).indicator (streamTail G)) (Ioi 0) :=
    Integrable.integrableOn ((integrable_indicator_iff measurableSet_Ioi).mpr
      G.g.benchmark_integrable)
  have h0 : 0 ≤ᵐ[Measure.pi I.law] best :=
    (General.ae_nonneg I).mono fun _ hz ↦ General.best_nonneg hz
  rw [General.prophet,I.finite.integral_eq_integral_meas_lt h0]
  refine (integral_congr_ae (f := fun x ↦ (Measure.pi I.law).real {z | x < best z})
    (g := fun x ↦ (1-noPrize N)*(Ioo 0 (prize G N)).indicator 1 x +
      noPrize N*((Ioo 0 G.g.a).indicator 1 x + (Ioi G.g.a).indicator (streamTail G) x)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae
      (volume.ae_ne G.g.a)] with x hx he
    exact unrounded_tail G D hm hN hb hx he
  erw [integral_add (hj.const_mul (1-noPrize N)) ((hi.add hT).const_mul (noPrize N)),
    integral_const_mul, integral_const_mul, integral_add hi hT,ei,ej,
    setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi G.g.price)]
  unfold RunningGame.benchmark streamTail
  ring

/-- First two union bounds, with a slightly enlarged quadratic error. -/
theorem upgrade_bounds (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    n*p - (n*p)^2 ≤ 1 - (1-p)^n ∧ 1 - (1-p)^n ≤ n*p := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ (1-p) n, Nat.cast_succ]
    have h₁ := mul_le_mul_of_nonneg_right ih.1 (sub_nonneg.mpr hp.2)
    have h₂ := mul_le_mul_of_nonneg_right ih.2 (sub_nonneg.mpr hp.2)
    have h₃ := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg p)
    constructor
    · nlinarith only [h₁,h₃,sq_nonneg p,mul_nonneg (sq_nonneg ((n:ℝ)*p)) hp.1]
    nlinarith only [h₂,h₃]

theorem prize_probability (hN : 0 < N) :
    0 ≤ 1-noPrize N ∧ 1-noPrize N ≤ 1/(N:ℝ) ∧
    1/(N:ℝ) - (1/(N:ℝ))^2 ≤ 1-noPrize N := by
  have h := upgrade_bounds N (prizeChance_mem hN)
  have he : (N:ℝ) * prizeChance N = 1/(N:ℝ) := by
    unfold prizeChance
    field_simp
  rw [he] at h
  refine ⟨sub_nonneg.mpr ?_,h.2,h.1⟩
  have hp := prizeChance_mem hN
  exact pow_le_one₀ (sub_nonneg.mpr hp.2) (sub_le_self _ hp.1)

/-- Explicit uniform version of the finite prophet error in the construction. -/
theorem unrounded_prophet_error (hm : 0 < m) (hN : 0 < N) (hb : G.cap < prize G N) :
    |General.prophet (unrounded G D hN hb) - G.g.benchmark| ≤
      (G.g.d + |G.g.benchmark-G.g.d|) / N := by
  obtain ⟨h0,h1,h2⟩ := prize_probability hN
  have h : |1/(N:ℝ)-(1-noPrize N)| ≤ (1/(N:ℝ))^2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith
  have he : (1/(N:ℝ))*prize G N = G.g.d := by unfold prize; field_simp
  have hf : (1/(N:ℝ))^2*prize G N = G.g.d / N := by unfold prize; field_simp
  rw [unrounded_prophet G D hm hN hb]
  have hp := (cap_nonneg G).trans hb.le
  calc
    _ = |-(1/(N:ℝ)-(1-noPrize N))*prize G N -
          (1-noPrize N)*(G.g.benchmark-G.g.d)| := by congr 1; linarith
    _ ≤ _ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_neg,abs_of_nonneg hp,abs_mul,abs_of_nonneg h0,add_div,← hf,
        div_eq_inv_mul |G.g.benchmark-G.g.d|, ← one_div]
      exact add_le_add (mul_le_mul_of_nonneg_right h hp)
        (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))

end ProphetSeparation.WidthBarrier

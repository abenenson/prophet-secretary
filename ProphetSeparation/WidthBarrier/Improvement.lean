module

public import ProphetSeparation.WidthBarrier.Centering
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Improvement over the reference policy

At a planted observation split the disagreement by the sure status. The
linearized special count is the only term that needs a predictor estimate.
The fourth moment controls disagreements far from either threshold.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open MeasureTheory Set Filter Real

variable {n m N k S : ℕ} {G : BaseGame} (D : Pools n m N) (H : Large G m N)
    (C : Controller n k S) (j : Fin n) {t v K a L : ℝ} {b : Bool} {F : Draw n → ℝ}

private lemma near_arithmetic (hm : 2 ≤ m) (hN : 4*m ≤ N) (hk : k ≤ m)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (ha : |a| ≤ K/m) :
    |a| * (√(k:ℝ) / 2 + L / 2 + m / (2 * √((N-k-1 : ℕ) : ℝ))) +
      K * (1/√(N:ℝ) + 1/(m:ℝ)) ≤
    2*K*((1+√(k:ℝ)+L)/m + 1/√(N:ℝ)) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hN' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hs : √(N:ℝ) ≤ 2 * √((N-k-1 : ℕ) : ℝ) := by
    rw [Real.sqrt_le_iff, mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by exact_mod_cast (show N ≤ 2^2*(N-k-1) by norm_num; omega)⟩
  have hh : (m:ℝ) / (2 * √((N-k-1 : ℕ) : ℝ)) ≤ m / √(N:ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hs
  refine (add_le_add_left (mul_le_mul ha (add_le_add_right hh _) (by positivity)
    (by positivity)) _).trans ?_
  field_simp
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK
  nlinarith [Real.sqrt_nonneg (N:ℝ),mul_nonneg hL (Real.sqrt_nonneg (N:ℝ)),
    mul_nonneg (Real.sqrt_nonneg (k:ℝ)) (Real.sqrt_nonneg (N:ℝ))]

private lemma planted_value (hF : Centered D H j t b K a F)
    (z : Sample n) (h : surePending D.s j t z = b) :
    let w := observeAt j t v z
    subsetValue G D H.bg_pos H.separation (w.1 j) (surePending D.s j (w.1 j) w)
      (pendingSet (w.1 j) ((D.R ∪ D.Z).erase j) w.1) = F z.1 := by
  have hu : surePending D.s j t (observeAt j t v z) = b := by
    by_cases he : j = D.s
    · simpa [surePending,he] using h
    simpa [surePending,observeAt,Ne.symm he,he] using h
  have hp : pendingSet t ((D.R ∪ D.Z).erase j) (observeAt j t v z).1 =
      pendingSet t ((D.R ∪ D.Z).erase j) z.1 := by
    refine Finset.filter_congr fun i hi ↦ ?_
    rw [observeAt]
    simp [(Finset.mem_erase.mp hi).1]
  rw [hF.value]
  simp only [show (observeAt j t v z).1 j = t by simp [observeAt],hu,hp]

/-- Both bounds hold for each status, with its probability included.
There is no division by the probability of survival. -/
theorem improvement_at (hN : 4*m ≤ N) (hk : k ≤ m) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hP : ∀ P : Program m (S+1), (∑ i, |P.corr i|) ≤ L)
    (ht : t ∈ Ico (0:ℝ) 1) (hF : Centered D H j t b K a F)
    (he : ∀ᵐ z ∂sampleLaw (H.game D),
      let w := observeAt j t v z
      continuation (reference G D) (H.game D) j w =
        subsetValue G D H.bg_pos H.separation (w.1 j) (surePending D.s j (w.1 j) w)
          (pendingSet (w.1 j) ((D.R ∪ D.Z).erase j) w.1)) :
    let τ := curve G b (1-t)
    let T := statusTest C (some D.s) j D.s t v b (decide (τ < v))
    let J := ∫ z, gain v τ (continuation (reference G D) (H.game D) j
      (observeAt j t v z)) (T z) ∂sampleLaw (H.game D)
    J ≤ 2*K*((1+√(k:ℝ)+L)/m + 1/√(N:ℝ)) ∧ (0 < |v-τ| → J ≤ K/(m:ℝ)^2 / |v-τ|^3) := by
  intro τ T J
  let I := H.game D
  let μ := sampleLaw I
  have hT : ∀ᵐ z ∂μ, T z ∈ Icc (0:ℝ) 1 :=
    ae_of_all _ fun z ↦ statusTest_mem C (some D.s) j D.s t v b _ z
  have hM : Measurable T := statusTest_measurable _ _ _ _ _ _ _ _
  have hfi : Integrable (fun z : Sample n ↦ F z.1) μ :=
    hF.integrable.comp_fst (Measure.pi I.law)
  have hi : Integrable (fun z : Sample n ↦ gain v τ (F z.1) (T z)) μ := by
    simp only [gain,mul_assoc]
    refine ((integrable_const v |>.sub hfi).bdd_mul hM.aestronglyMeasurable (c := 1)
      (hT.mono fun z hz ↦ ?_)).const_mul _
    exact (Real.norm_of_nonneg hz.1).le.trans hz.2
  have hj : J = ∫ z, gain v τ (F z.1) (T z) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [he] with z hz
    by_cases h : surePending D.s j t z = b
    · rw [hz.trans (planted_value D H j hF z h)]
    simp [T,statusTest,h,gain]
  rw [hj]
  constructor
  · let R := D.R.erase j
    let Z := D.Z.erase j
    let r (x : Draw n) := pendingCount t R x - R.card * (1-t)
    let e (x : Draw n) := F x - τ - a*r x
    have hR : R.card ≤ m := Finset.card_erase_le.trans_eq D.cardR
    have hZ : N-1 ≤ Z.card := by
      unfold Z
      rw [Finset.card_erase_eq_ite,D.cardZ]
      split <;> omega
    have hd : Disjoint R Z :=
      D.apart.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
    have hu : Disjoint (R ∪ Z) {j,D.s} := by
      rw [show R ∪ Z = (D.R ∪ D.Z).erase j from (Finset.erase_union_distrib _ _ _).symm,
        D.cover]
      simp [Finset.disjoint_left]
    have hs : Disjoint (R ∪ Z) (some D.s).toFinset :=
      hu.mono_right (by simp)
    have hc := status_matching I C (some D.s) j D.s t v b (decide (τ < v)) H.special
      hN hk R Z hR hZ hd hs hu (Ico_subset_Icc_self ht) hL hP
    have hr : Integrable r (dates n) :=
      ((memLp_finsetSum R (fun i _ ↦ pending_mem t i)).integrable (by norm_num)).sub
        (integrable_const _)
    have hei : Integrable e (dates n) :=
      (hF.integrable.sub (integrable_const _)).sub (hr.const_mul a)
    have he' : (∫ z : Sample n, |e z.1| ∂μ) ≤ K * (1/√(N:ℝ) + 1/(m:ℝ)) := by
      erw [integral_fun_fst (fun x ↦ |e x|),probReal_univ,one_smul]
      exact hF.remainder
    exact (near_estimate hT hM.aestronglyMeasurable (a := a)
      (ae_of_all _ (fun z ↦ (add_sub_cancel _ _).symm))
      (hr.comp_fst (Measure.pi I.law)) (hei.comp_fst (Measure.pi I.law)) hc hi).trans
      ((add_le_add_right he' _).trans (near_arithmetic H.special hN hk hK hL hF.coefficient))
  intro hg
  refine far_estimate hT hg (hF.integrable_fourth.comp_fst (Measure.pi I.law)) ?_ hi
  erw [integral_fun_fst (fun x ↦ |F x - τ|^4),probReal_univ,one_smul]
  exact hF.fourth

/-- The controller improvement bound is uniform in both populations, the
designation set, and the transition table. The predictor estimate is the
only condition involving the state count. -/
theorem strip_improvement (G : BaseGame) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {n m N k S : ℕ} (D : Pools n m N) (H : Large G m N)
        (C : Controller n k S) (ρ L : ℝ),
        4*m ≤ N → k ≤ m → 0 < ρ → 0 ≤ L →
        (∀ P : Program m (S+1), (∑ i, |P.corr i|) ≤ L) →
        C.reward (H.game D) (some D.s) - timedReward (H.game D) (reference G D) ≤
          K*(ρ*((1+√(k:ℝ)+L)/m + 1/√(N:ℝ)) + 1/((m:ℝ)^2*ρ^2)) := by
  obtain ⟨K,hK,center⟩ := centered_continuation G
  have hs := G.slope_pos
  have hr := G.g.rate_nonneg
  refine ⟨(1+G.g.rate)*(16*K/G.slope),by positivity,?_⟩
  intro n m N k S D H C ρ L hN hk hρ hL hP
  let U := (1+√(k:ℝ)+L)/m + 1/√(N:ℝ)
  have hu : 0 ≤ U := by unfold U; positivity
  have hm := H.pos
  refine (construction_strips G D hm H.bg_pos H.separation C hρ
    (show 0 ≤ 2*K*U by positivity) (show 0 ≤ K/(m:ℝ)^2 by positivity) ?_).trans ?_
  · intro j
    have he := observeAt_ae (H.game D) j (continuation_subset j G D H.bg_pos H.separation)
    filter_upwards [ae_restrict_of_ae he] with v hv
    intro b
    have hd : ∀ᵐ t ∂dateLaw, t ∈ Ico (0:ℝ) 1 := by
      rw [dateLaw,Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]
      exact ae_restrict_mem measurableSet_Ico
    filter_upwards [hv,hd] with t ht ht'
    obtain ⟨a,F,hF⟩ := center D H j t b ht'
    exact improvement_at D H C j hN hk hK.le hL hP ht' hF ht
  · change _ ≤ (1+G.g.rate)*(16*K/G.slope) * (ρ*U + _)
    rw [mul_assoc (1+G.g.rate)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    field_simp
    nlinarith [mul_nonneg (mul_nonneg hu (sq_nonneg (m:ℝ))) (pow_pos hρ 3).le]

end ProphetSeparation.WidthBarrier

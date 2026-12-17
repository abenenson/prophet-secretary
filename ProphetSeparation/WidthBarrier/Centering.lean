module

public import ProphetSeparation.WidthBarrier.Conditional
public import ProphetSeparation.WidthBarrier.Aggregate
import Mathlib.Tactic.Linarith

/-!
# Centering at the base threshold

Average the pending subset over the original clocks. Resampling the pending
ordinary observations recovers their unconditional clocks, while the sure
clock, when pending, is independent and uniform on the remaining interval.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open MeasureTheory Set Filter Real

variable {n m N : ℕ} {G : BaseGame} (D : Pools n m N) (H : Large G m N)
variable {t : ℝ} (b : Bool)

private def calendar (t : ℝ) (b : Bool) (r : ℝ) := if b then t+(1-t)*r else t

private lemma subset_calendar (t : ℝ) (B : Finset (Fin n)) (hB : D.s ∉ B) :
    let μ := sampleLaw (H.game D)
    subsetValue G D H.bg_pos H.separation t b B =
      ∫ p : ℝ × Sample n, suffix G N B t (calendar t b p.1)
        (futureDates t p.2.1,p.2.2) ∂dateLaw.prod μ := by
  let I := H.game D
  let p (z : ℝ × Sample n) : Sample n := (Function.update z.2.1 D.s z.1,z.2.2)
  have hp : MeasurePreserving p (dateLaw.prod (sampleLaw I)) (sampleLaw I) := by
    have h := (refresh (fun _ : Fin n ↦ dateLaw) D.s).comp Measure.measurePreserving_swap
    exact (h.prod (MeasurePreserving.id (Measure.pi I.law))).comp
      (measurePreserving_prodAssoc dateLaw (dates n) (Measure.pi I.law)).symm
  have hi := futurePay_integrable G D H.bg_pos H.separation t b B
  have hm := integral_map hp.measurable.aemeasurable (f := futurePay G D t b B)
    (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)
  rw [hp.map_eq] at hm
  refine hm.trans (integral_congr_ae (ae_of_all _ fun z ↦ ?_))
  have hx : futureDates t (p z).1 D.s = t+(1-t)*z.1 := by simp [futureDates,p]
  dsimp only
  rw [futurePay,hx]
  apply suffix_congr
  intro i hi
  have h : i ≠ D.s := fun e ↦ hB (e ▸ hi)
  exact ⟨by simp [p,futureDates,h], rfl⟩

theorem subset_mean (A : Finset (Fin n)) (ha : D.s ∉ A) (ht : t ∈ Ico (0:ℝ) 1) :
    (∫ x, subsetValue G D H.bg_pos H.separation t b (pendingSet t A x) ∂dates n) =
      suffixMean G (H.game D) N A t b := by
  let I := H.game D
  let μ := sampleLaw I
  let F (z : ℝ × Sample n) := suffix G N A t (calendar t b z.1) z.2
  have hi (i : Fin n) : Integrable (fun z : Sample n ↦ ‖z.2 i‖) μ :=
    ((((measurePreserving_eval I.law i).integrable_comp
      (General.integrable_offer I i).aestronglyMeasurable).mpr
        (General.integrable_offer I i)).comp_snd (dates n)).norm
  have hF : Integrable F (dateLaw.prod μ) := by
    refine (((integrable_finsetSum A (fun i _ ↦ hi i)).add
      (integrable_const G.g.a)).comp_snd dateLaw).mono' ?_ (ae_of_all _ fun z ↦
        suffix_bound G A _ _ _)
    have hc : Measurable (calendar t b) := by unfold calendar; split <;> fun_prop
    exact (suffix_measurable G N A t (hc.comp measurable_fst) measurable_snd).aestronglyMeasurable
  let T (p : Sample n × ℝ × Sample n) := (p.2.1,renew t p.1 p.2.2)
  have hp : MeasurePreserving T (μ.prod (dateLaw.prod μ)) (dateLaw.prod μ) := by
    have h := (measurePreserving_prodAssoc dateLaw μ μ).comp
      ((Measure.measurePreserving_swap (μ := μ) (ν := dateLaw)).prod
        (MeasurePreserving.id μ))
    exact ((MeasurePreserving.id dateLaw).prod (renew_preserving I
      (Ico_subset_Icc_self ht))).comp (h.comp (measurePreserving_prodAssoc μ dateLaw μ).symm)
  have hm := integral_map hp.measurable.aemeasurable (f := F)
    (by rw [hp.map_eq]; exact hF.aestronglyMeasurable)
  erw [hp.map_eq,integral_prod F hF,integral_prod _ ((hp.integrable_comp
    hF.aestronglyMeasurable).mpr hF)] at hm
  let f (x : Draw n) := subsetValue G D H.bg_pos H.separation t b (pendingSet t A x)
  have h : (∫ x, f x ∂dates n) = ∫ z : Sample n, f z.1 ∂μ := by
    simp [μ,sampleLaw,integral_fun_fst,dates]
  refine h.trans (Eq.trans ?_ (hm.symm.trans ?_))
  · refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    refine (subset_calendar D H b t _ (fun h ↦ ha (Finset.mem_filter.mp h).1)).trans ?_
    exact integral_congr_ae (ae_of_all _ fun p ↦ (suffix_renew G N A t _ z p.2).symm)
  change (∫ r, fixedReward G I N A t (calendar t b r) ∂dateLaw) = _
  cases b
  · simp [suffixMean,calendar,I]
  simp only [suffixMean,ite_true,calendar]
  rw [← average_future]
  exact (mul_div_cancel_left₀ _ (sub_pos.mpr ht.2).ne').symm

/-- The linear term charges only the centered special count. The error
and fourth moment are evaluated before testing controller survival. -/
structure Centered (D : Pools n m N) (H : Large G m N) (j : Fin n) (t : ℝ)
    (b : Bool) (K a : ℝ) (F : Draw n → ℝ) : Prop where
  value : ∀ x, F x = subsetValue G D H.bg_pos H.separation t b
    (pendingSet t ((D.R ∪ D.Z).erase j) x)
  integrable : Integrable F (dates n)
  integrable_fourth : Integrable (fun x ↦ |F x - curve G b (1-t)|^4) (dates n)
  coefficient : |a| ≤ K/m
  remainder : (∫ x, |F x - curve G b (1-t) -
      a * (pendingCount t (D.R.erase j) x - (D.R.erase j).card * (1-t))| ∂dates n) ≤
    K * (1/√(N:ℝ) + 1/(m:ℝ))
  fourth : (∫ x, |F x - curve G b (1-t)|^4 ∂dates n) ≤ K / (m:ℝ)^2

theorem centered_continuation (G : BaseGame) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n m N : ℕ} (D : Pools n m N) (H : Large G m N)
      (j : Fin n) (t : ℝ) (b : Bool), t ∈ Ico (0:ℝ) 1 →
      ∃ a F, Centered D H j t b K a F := by
  obtain ⟨K,hK,ins⟩ := insertion G
  let L := max K (aggregateConstant G)
  obtain ⟨M,hM,mom⟩ := count_moments L (hK.le.trans (le_max_left _ _))
  refine ⟨M,hM,?_⟩
  intro n m N D H j t b ht
  obtain ⟨f,hf,he⟩ := ins D H.bg_pos H.separation t b H.special H.background ht
  let R := D.R.erase j
  let Z := D.Z.erase j
  have hr : R.card ≤ m := Finset.card_erase_le.trans_eq D.cardR
  have hz : Z.card ≤ N := Finset.card_erase_le.trans_eq D.cardZ
  have hd : Disjoint R Z := D.apart.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hl : K ≤ L := le_max_left _ _
  have hdiff : CountDifferences m N R.card Z.card L f :=
    ⟨fun i j hi hj ↦ (hf.special i j (hi.trans_le hr) (hj.trans hz)).trans
      (div_le_div_of_nonneg_right hl (by positivity)),
     fun i j hi hj ↦ (hf.background i j (hi.trans hr) (hj.trans_le hz)).trans
      (div_le_div_of_nonneg_right hl (by positivity)),
     fun i j hi hj ↦ (hf.second i j (hi.trans hr) (hj.trans hz)).trans
      (div_le_div_of_nonneg_right hl (by positivity))⟩
  let F (x : Draw n) := f (pendingSet t R x).card (pendingSet t Z x).card
  have hF (x) : F x = subsetValue G D H.bg_pos H.separation t b
      (pendingSet t ((D.R ∪ D.Z).erase j) x) := by
    rw [Finset.erase_union_distrib,pendingSet,Finset.filter_union]
    exact (he _ ((Finset.filter_subset _ _).trans (Finset.erase_subset j D.R))
      _ ((Finset.filter_subset _ _).trans (Finset.erase_subset j D.Z))).symm
  have hh : |(∫ x, F x ∂dates n) - curve G b (1-t)| ≤ L * (1/(m:ℝ) + 1/(N:ℝ)) := by
    simp_rw [hF]
    rw [subset_mean D H b _ (by simp [D.cover]) ht]
    exact (suffix_mean_bound D H j ht b).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨a,ha,he',h4⟩ := mom t _ R Z f H.special H.background hr hz hd
    (Ico_subset_Icc_self ht) hdiff hh
  exact ⟨a,F,hF,integrable_counts t R Z f,
    integrable_counts t R Z (fun i j ↦ |f i j - curve G b (1-t)|^4),ha,he',h4⟩

end ProphetSeparation.WidthBarrier

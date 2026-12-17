module

public import ProphetSeparation.WidthBarrier.Refresh
public import ProphetSeparation.WidthBarrier.Insertion
import Mathlib.Tactic.Linarith

/-!
# Conditioning on the history through the current offer

Future resampling fixes the revealed observations. Conversely, the integral
over the fresh sample depends only on the revealed observations. This gives
a version of the conditional expectation under the full sample law.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open MeasureTheory Set Filter

variable {n : ℕ} (j : Fin n)

private lemma prior_iff (t : ℝ) (x : Draw n) (i : Fin n) :
    i ∈ prior t x ↔ x i < t := by
  have hi := (List.mem_ofFn' (Tuple.sort x) i).mpr ((Tuple.sort x).surjective i)
  simp [prior,hi]

private lemma prior_sorted {x : Draw n} (hx : Function.Injective x) (t : ℝ) :
    (prior t x).Pairwise (fun i k ↦ x k < x i) := by
  have ho : (List.ofFn (Tuple.sort x)).Pairwise (fun i k ↦ x i < x k) :=
    List.pairwise_ofFn.mpr ((Tuple.monotone_sort x).strictMono_of_injective
      (hx.comp (Tuple.sort x).injective))
  exact List.pairwise_reverse.mpr (ho.filter _)

private lemma history_renew {z y : Sample n} (hz : Function.Injective z.1)
    (ht : z.1 j ≤ 1) (hy : ∀ i, 0 < y.1 i)
    (hw : Function.Injective (renew (z.1 j) z y).1) :
    let w := renew (z.1 j) z y
    history (w.1 j) w.2 w.1 = history (z.1 j) z.2 z.1 := by
  let w := renew (z.1 j) z y
  let t := z.1 j
  have hh (i) : w.1 i < t ↔ z.1 i < t := by
    dsimp [w,renew,futureDates]
    split
    · exact iff_of_false (not_lt.mpr (le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr ht) (hy _).le))) (not_lt.mpr (by order))
    · rfl
  have he (i) (hi : i ∈ prior t w.1) : w.1 i = z.1 i ∧ w.2 i = z.2 i := by
    have h := (hh i).mp ((prior_iff _ _ _).mp hi)
    simp [w,renew,not_lt.mpr (show z.1 i ≤ z.1 j from h.le)]
  have hn (x : Draw n) : (prior t x).Nodup :=
    List.nodup_reverse.mpr ((List.nodup_ofFn.mpr (Tuple.sort x).injective).filter _)
  have hp := (List.perm_ext_iff_of_nodup (hn w.1) (hn z.1)).mpr
    (fun i ↦ by rw [prior_iff,prior_iff]; exact hh i)
  let : Std.Antisymm (fun i k ↦ z.1 k < z.1 i) :=
    ⟨fun _ _ h g ↦ (lt_asymm h g).elim⟩
  have hl : prior t w.1 = prior t z.1 := hp.eq_of_pairwise'
    ((prior_sorted hw t).imp_of_mem (by
      intro i k hi hk h
      rwa [← (he i hi).1,← (he k hk).1])) (prior_sorted hz t)
  change history (w.1 j) w.2 w.1 = history t z.2 z.1
  rw [show w.1 j = t by simp [w,renew,t],history,history,← hl]
  exact List.map_congr_left fun i hi ↦ by simp [(he i hi).1,(he i hi).2]

/-- Keep the actual past and current observation. Use placeholders for
every other label, including ties other than the current label. -/
private def pastView (z : Sample n) : Sample n :=
  (fun i ↦ if i = j ∨ z.1 i < z.1 j then z.1 i else z.1 j + 1,
   fun i ↦ if i = j ∨ z.1 i < z.1 j then z.2 i else 0)

private lemma pastView_meas : Measurable[revealed j] (pastView j) := by
  have hm : Measurable (pastView j) := by
    apply Measurable.prodMk <;> apply Measurable.of_eval <;> intro i <;>
      exact Measurable.ite ((MeasurableSet.const _).union
        (measurableSet_lt ((measurable_pi_apply i).comp measurable_fst)
          ((measurable_pi_apply j).comp measurable_fst))) (by fun_prop) (by fun_prop)
  intro s hs
  refine ⟨hm hs,?_⟩
  intro z w hh he hv
  have hl (i u v) (x : Sample n) :
      (i,u,v) ∈ history (x.1 j) x.2 x.1 ↔ x.1 i < x.1 j ∧ x.1 i = u ∧ x.2 i = v := by
    simp [history,prior_iff]
  have H (i : Fin n) : (z.1 i < z.1 j ↔ w.1 i < w.1 j) ∧
      (z.1 i < z.1 j → z.1 i = w.1 i ∧ z.2 i = w.2 i) := by
    have h (u v) := (hl i u v z).symm.trans ((show (i,u,v) ∈ history (z.1 j) z.2 z.1 ↔
      (i,u,v) ∈ history (w.1 j) w.2 w.1 by rw [hh]).trans (hl i u v w))
    exact ⟨⟨fun a ↦ ((h _ _).mp ⟨a,rfl,rfl⟩).1,fun a ↦ ((h _ _).mpr ⟨a,rfl,rfl⟩).1⟩,
      fun a ↦ ((h _ _).mpr ⟨((h _ _).mp ⟨a,rfl,rfl⟩).1,rfl,rfl⟩).2⟩
  have e : pastView j z = pastView j w := by
    ext i <;> by_cases hi : i = j
    all_goals try subst i; simp [pastView,he,hv]
    all_goals
      simp only [pastView,hi,false_or,(H i).1]
      by_cases h : z.1 i < z.1 j
      · simp [(H i).1.mp h,((H i).2 h).1,((H i).2 h).2]
      · simp [mt (H i).1.mpr h,he]
  exact iff_of_eq (congrArg (· ∈ s) e)

private lemma pastView_renew {z : Sample n} (hz : Function.Injective z.1) (y : Sample n) :
    renew ((pastView j z).1 j) (pastView j z) y = renew (z.1 j) z y := by
  ext i <;> by_cases hi : i = j
  all_goals try subst i; simp [pastView,renew]
  all_goals
    rcases lt_or_gt_of_ne (hz.ne hi) with h | h
    · simp [pastView,renew,h]
    · simp [pastView,renew,h,hi,h.not_gt]

variable (I : General.Instance n)

theorem sample_dates :
    ∀ᵐ z ∂sampleLaw I, Function.Injective z.1 ∧ ∀ i, z.1 i ∈ Ioc (0:ℝ) 1 := by
  have h : ∀ᵐ x ∂dates n, ∀ i, x i ∈ Ioc (0:ℝ) 1 := by
    exact ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ dateLaw) i).quasiMeasurePreserving.ae
        (ae_restrict_mem measurableSet_Ioc)
  exact (Measure.quasiMeasurePreserving_fst.ae distinct_dates).and
    (Measure.quasiMeasurePreserving_fst.ae h)

private lemma renewed_meas {f : Sample n → ℝ} (hf : Integrable f (sampleLaw I)) :
    AEStronglyMeasurable[revealed j] (fun z : Sample n ↦
      ∫ y, f (renew (z.1 j) z y) ∂sampleLaw I) (sampleLaw I) := by
  let F := hf.aestronglyMeasurable.mk f
  have hF : StronglyMeasurable F := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have h := hF.comp_measurable
    (show Measurable fun p : Sample n × Sample n ↦ renew (p.1.1 j) p.1 p.2 from
      (renew_at_preserving I j).measurable)
  have hm := (h.integral_prod_right' (ν := sampleLaw I)).comp_measurable (pastView_meas j)
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [sample_dates I,Measure.ae_ae_of_ae_prod
    ((renew_at_preserving I j).quasiMeasurePreserving.ae hf.aestronglyMeasurable.ae_eq_mk)]
      with z hz he
  refine integral_congr_ae ?_
  filter_upwards [he] with y hy
  change F (renew ((pastView j z).1 j) (pastView j z) y) = _
  rw [pastView_renew j hz.1]
  exact hy.symm

theorem conditional_renew {f : Sample n → ℝ} (hf : Integrable f (sampleLaw I)) :
    (sampleLaw I)[f | revealed j] =ᵐ[sampleLaw I]
      fun z : Sample n ↦ ∫ y, f (renew (z.1 j) z y) ∂sampleLaw I := by
  let μ := sampleLaw I
  let r (p : Sample n × Sample n) := renew (p.1.1 j) p.1 p.2
  have hp : MeasurePreserving r (μ.prod μ) μ := renew_at_preserving I j
  have hi := (hp.integrable_comp hf.aestronglyMeasurable).mpr hf
  refine (ae_eq_condExp_of_forall_setIntegral_eq (revealed_le j) hf
    (fun _ _ _ ↦ hi.integral_prod_left.integrableOn) ?_ (renewed_meas j I hf)).symm
  intro s hs _
  have hs' := (revealed_le j) _ hs
  have hsi := hf.indicator hs'
  have hm := integral_map hp.measurable.aemeasurable (f := s.indicator f)
    (by rw [hp.map_eq]; exact hsi.aestronglyMeasurable)
  rw [hp.map_eq] at hm
  have hi' := hi.indicator (measurable_fst hs')
  rw [← integral_indicator hs',← integral_indicator hs',hm]
  refine Eq.trans ?_ ((integral_prod _ hi').symm.trans (integral_congr_ae ?_))
  · refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases h : z ∈ s <;> simp [Set.indicator,h,r,μ]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (sample_dates I),
    Measure.quasiMeasurePreserving_snd.ae (sample_dates I),
    hp.quasiMeasurePreserving.ae (sample_dates I)] with p hx hy hw
  have hh := history_renew j hx.1 (hx.2 j).2 (fun i ↦ (hy.2 i).1) hw.1
  have he := hs.2 (r p) p.1 hh (by simp [r,renew]) (by simp [r,renew])
  by_cases h : r p ∈ s
  · rw [indicator_of_mem h, indicator_of_mem (show p ∈ Prod.fst ⁻¹' s from he.mp h)]
    rfl
  rw [indicator_of_notMem h,indicator_of_notMem (show p ∉ Prod.fst ⁻¹' s from mt he.mpr h)]

variable (G : BaseGame) {m N : ℕ} (D : Pools n m N)

theorem suffix_renew (N : ℕ) (A : Finset (Fin n)) (t s : ℝ) (z y : Sample n) :
    suffix G N A t s (renew t z y) =
      suffix G N (pendingSet t A z.1) t s (futureDates t y.1,y.2) := by
  let p := (futureDates t y.1,y.2)
  let w := renew t z y
  have hn (q : Test) (B : Finset (Fin n)) (v : ℝ) :
      q.noHit B t v w = q.noHit (pendingSet t B z.1) t v p := by
    unfold Test.noHit pendingSet
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases h : t < z.1 i
    · simp [w,renew,p,h]
    simp [w,renew,h,Test.miss,mem_Ioc]
  have ht (q : Test) (v b : ℝ) :
      q.terminal A t v b w = q.terminal (pendingSet t A z.1) t v b p := by
    rw [Test.terminal,Test.terminal,hn]
    congr 1
    unfold Test.firstPayment pendingSet
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Test.paymentAt,hn,pendingSet,Finset.filter_erase,Test.paymentAt]
    by_cases h : t < z.1 i
    · simp [w,renew,p,h]
    simp [w,renew,h,mem_Ioc]
  unfold suffix
  split <;> exact ht _ _ _

private lemma suffix_past (N : ℕ) (A : Finset (Fin n)) {s t : ℝ} (hs : s ≤ t)
    (z : Sample n) : suffix G N A t s z = suffix G N A t t z := by
  have he (i : Fin n) (v : ℝ) :
      (z.1 i ∈ Ioc t v ∧ (fixedTest G N s).take (z.1 i) (z.2 i)) ↔
      (z.1 i ∈ Ioc t v ∧ (fixedTest G N t).take (z.1 i) (z.2 i)) := by
    refine and_congr_right fun h ↦ ?_
    simp [fixedTest,threshold,h.1.not_ge,(hs.trans_lt h.1).not_ge]
  simp only [suffix,hs.not_gt,lt_self_iff_false,false_and,ite_false,Test.terminal,
    Test.firstPayment,Test.paymentAt,Test.noHit,Test.miss,he]

/-- The continuation in the hybrid identity averages only fresh future
observations. It depends on the pending ordinary subset and the sure status. -/
theorem continuation_subset (hN : 0 < N) (hb : G.cap < prize G N) :
    let I := unrounded G D hN hb
    ∀ᵐ z ∂sampleLaw I, continuation (reference G D) I j z =
      subsetValue G D hN hb (z.1 j) (surePending D.s j (z.1 j) z)
        (pendingSet (z.1 j) ((D.R ∪ D.Z).erase j) z.1) := by
  let I := unrounded G D hN hb
  have h := conditional_renew j I
    (following_integrable (reference G D) I (reference_borel G D) j)
  filter_upwards [h,Measure.ae_ae_of_ae_prod ((renew_at_preserving I j).quasiMeasurePreserving.ae
    (following_suffix G D hN hb j))] with z hz he
  refine hz.trans (integral_congr_ae ?_)
  filter_upwards [he] with y hy
  refine hy.trans ?_
  have hc : (renew (z.1 j) z y).1 j = z.1 j := by simp [renew]
  rw [hc,suffix_renew,futurePay]
  by_cases hs : z.1 j < z.1 D.s
  · have hj : j ≠ D.s := fun e ↦ hs.ne (congrArg z.1 e)
    simp [surePending,renew,hs,hj]
  simp only [renew,surePending,hs,ite_false,and_false,decide_false,Bool.false_eq_true]
  exact suffix_past G N _ (le_of_not_gt hs) _

end ProphetSeparation.WidthBarrier

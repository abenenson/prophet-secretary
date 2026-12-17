module

public import ProphetSeparation.WidthBarrier.Reference
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith

/-!
# Averaging the sure date

Until the sure event, all calendars with later sure dates use the same
ordinary acceptance set. At the event the terminal payment or post-sure
potential contributes the maximum in the pending equation.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open MeasureTheory
open Set (Icc Ioc Ioo uIcc uIcc_of_le uIoc_of_le)

variable {n : ℕ} {t s : ℝ}


/-- Integrate a cumulative rate against a uniform terminal clock. -/
theorem triangular {f : ℝ → ℝ} (hi : IntervalIntegrable f volume t 1) :
    (∫ s in t..1, ∫ u in t..s, f u) = ∫ u in t..1, (1-u)*f u := by
  have h := hi.absolutelyContinuousOnInterval_intervalIntegral (c := t) Set.left_mem_uIcc
  have hu : AbsolutelyContinuousOnInterval (fun u : ℝ ↦ 1-u) t 1 :=
    (show ContDiffOn ℝ 1 (fun u : ℝ ↦ 1-u) (uIcc t 1) from
      contDiffOn_const.sub contDiffOn_id).absolutelyContinuousOnInterval
  have he := hu.integral_mul_deriv_eq_deriv_mul h
  have hd (x : ℝ) : deriv (fun u : ℝ ↦ 1-u) x = -1 :=
    ((hasDerivAt_id' x).const_sub (1:ℝ)).deriv
  simp only [hd,sub_self,zero_mul,intervalIntegral.integral_same,mul_zero,neg_one_mul,
    intervalIntegral.integral_neg,zero_sub,neg_neg] at he
  rw [← he]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hi.ae_hasDerivAt_integral] with u hu' hx
  rw [(hu' (Set.uIoc_subset_uIcc hx) t Set.left_mem_uIcc).deriv]

variable (G : BaseGame) (I : General.Instance n) (N : ℕ) (A : Finset (Fin n))

/-- Survival ignoring the sure arrival, at a fixed sure date s. -/
def alive (t s : ℝ) := survival A t ((fixedTest G N s).rate I)

/-- Unconditional ordinary payment density. -/
def income (t s : ℝ) :=
  firstDensity A t ((fixedTest G N s).rate I) ((fixedTest G N s).payment I)

/-- Difference of the conditional finite and running-game rates, evaluated
at a continuation value v. -/
def excess (t s : ℝ) :=
  let a := (fixedTest G N s).rate I
  G.g.discrepancy (hazard A t a a) (hazard A t a ((fixedTest G N s).payment I))

/-- Positivity of all denominators for every possible sure date. -/
def positiveQuiet (t : ℝ) : Prop :=
  ∀ s ∈ Icc t 1, ∀ u ∈ Icc t 1, ∀ i ∈ A, 0 < quiet t ((fixedTest G N s).rate I i) u

private lemma date_interval {f : ℝ → ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hi : Integrable f dateLaw) :
    IntervalIntegrable f volume t 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr
    (IntegrableOn.mono_set hi (Set.Ioc_subset_Ioc ht.1 le_rfl))

theorem income_integrable (ht : t ∈ Icc (0:ℝ) 1) (s : ℝ) :
    IntervalIntegrable (income G I N A t s) volume t 1 :=
  firstDensity_integrable (fun _ _ ↦ date_interval ht ((fixedTest G N s).rate_integrable I _))
    (fun _ _ ↦ date_interval ht ((fixedTest G N s).payment_integrable I _))

theorem alive_ac (ht : t ∈ Icc (0:ℝ) 1) (s : ℝ) :
    AbsolutelyContinuousOnInterval (alive G I N A t s) t 1 :=
  survival_ac (fun _ _ ↦ date_interval ht ((fixedTest G N s).rate_integrable I _))

theorem alive_mem (ht : t ∈ Icc (0:ℝ) 1) (s : ℝ) {u : ℝ} (hu : u ∈ Icc t 1) :
    alive G I N A t s u ∈ Icc (0:ℝ) 1 := by
  rw [alive,← Test.survival_eq _ I A ht.1 hu]
  have hi := (fixedTest G N s).noHit_integrable I A t u
  have hb := (fixedTest G N s).noHit_bounds A t u
  exact ⟨integral_nonneg fun _ ↦ (hb _).1, (integral_mono hi (integrable_const 1)
    (fun x ↦ (hb x).2)).trans (by simp)⟩

theorem fixedReward_integrable (t : ℝ) :
    Integrable (fixedReward G I N A t) dateLaw := by
  have hi (i : Fin n) : Integrable (fun z : Sample n ↦ ‖z.2 i‖) (sampleLaw I) :=
    ((((measurePreserving_eval I.law i).integrable_comp
      (General.integrable_offer I i).aestronglyMeasurable).mpr
        (General.integrable_offer I i)).comp_snd (dates n)).norm
  have hu := ((integrable_finsetSum A (fun i _ ↦ hi i)).add
    (integrable_const G.g.a)).comp_snd dateLaw
  exact (hu.mono' (suffix_measurable G N A t measurable_fst measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ suffix_bound G _ _ _ _)).integral_prod_left

private lemma test_pre {u : ℝ} (hu : u ≤ s) (hs : s ≤ 1) (x : ℝ) :
    (fixedTest G N s).take u x = (fixedTest G N 1).take u x := by
  simp [fixedTest,threshold,hu,hu.trans hs]

private lemma quiet_pre (hs : s ≤ 1) {u : ℝ} (hu : u ∈ Icc t s) (i : Fin n) :
    quiet t ((fixedTest G N s).rate I i) u = quiet t ((fixedTest G N 1).rate I i) u := by
  unfold quiet
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hu.1]
  intro x hx
  unfold Test.rate
  simp_rw [test_pre G N (hx.2.trans hu.2) hs]

theorem alive_pre (hs : s ∈ Icc t 1) {u : ℝ} (hu : u ∈ Icc t s) :
    alive G I N A t s u = alive G I N A t 1 u :=
  Finset.prod_congr rfl fun i _ ↦ quiet_pre G I N hs.2 hu i

theorem income_pre (hs : s ∈ Icc t 1) {u : ℝ} (hu : u ∈ Icc t s) :
    income G I N A t s u = income G I N A t 1 u := by
  unfold income firstDensity
  apply Finset.sum_congr rfl
  intro i _
  have he := alive_pre G I N (A.erase i) hs hu
  unfold alive at he
  rw [he]
  unfold Test.payment
  simp_rw [test_pre G N hu.2 hs.2]

theorem excess_pre (hs : s ∈ Icc t 1) {u : ℝ} (hu : u ∈ Icc t s) (v : ℝ) :
    excess G I N A t s u v = excess G I N A t 1 u v := by
  unfold excess RunningGame.discrepancy hazard
  simp only [quiet_pre G I N hs.2 hu]
  unfold Test.payment Test.rate
  simp_rw [test_pre G N hu.2 hs.2]

/-- Reward accumulated before the sure event plus its Bellman boundary term. -/
def boundaryValue (t s : ℝ) :=
  (∫ u in t..s, income G I N A t 1 u) + alive G I N A t 1 s * max G.g.a (G.g.X (1-s))

/-- Correction after the sure date, present only if the sure price is declined. -/
def afterError (t s : ℝ) :=
  if G.g.X (1-s) < G.g.a then 0 else
    ∫ u in s..1, alive G I N A t s u * excess G I N A t s u (G.g.X (1-u))

def beforeError (t u : ℝ) :=
  (1-u)*alive G I N A t 1 u * excess G I N A t 1 u (G.g.Y (1-u))

private lemma after_eq (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc t 1)
    (hq : positiveQuiet G I N A t) :
    (∫ u in s..1, income G I N A t s u) = alive G I N A t s s * G.g.X (1-s) +
      ∫ u in s..1, alive G I N A t s u * excess G I N A t s u (G.g.X (1-u)) :=
  after_sure G.g ht (fun _ _ ↦ date_interval ht ((fixedTest G N s).rate_integrable I _))
    (fun _ _ ↦ date_interval ht ((fixedTest G N s).payment_integrable I _)) (hq s hs) hs

/-- When the sure label is gone there is only a post-sure correction. -/
theorem post_reward (ht : t ∈ Icc (0:ℝ) 1) (hq : positiveQuiet G I N A t) :
    fixedReward G I N A t t = G.g.X (1-t) +
      ∫ u in t..1, alive G I N A t t u * excess G I N A t t u (G.g.X (1-u)) := by
  simp only [fixedReward,suffix,lt_self_iff_false,false_and,↓reduceIte,
    Test.terminal_integral _ I A _ ht.1 (Set.right_mem_Icc.mpr ht.2),mul_zero,add_zero]
  have he := after_eq G I N A ht (Set.left_mem_Icc.mpr ht.2) hq
  have hi : alive G I N A t t t = 1 := survival_initial _ _ _
  rw [hi,one_mul] at he
  exact he

theorem fixedReward_split (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Ioc t 1)
    (hq : positiveQuiet G I N A t) :
    fixedReward G I N A t s = boundaryValue G I N A t s + afterError G I N A t s := by
  have hs' : s ∈ Icc t 1 := Set.Ioc_subset_Icc_self hs
  have he : (∫ u in t..s, income G I N A t s u) = ∫ u in t..s, income G I N A t 1 u := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1.le]
    exact fun _ hu ↦ income_pre G I N A hs' hu
  have hp := alive_pre G I N A hs' (Set.right_mem_Icc.mpr hs.1.le)
  unfold fixedReward boundaryValue afterError
  by_cases h : G.g.X (1-s) < G.g.a
  · simp only [suffix,hs.1,h,true_and,↓reduceIte,max_eq_left h.le,add_zero]
    rw [Test.terminal_integral _ I A _ ht.1 hs', ← he, ← hp]
    rfl
  simp only [suffix,h,and_false,↓reduceIte,max_eq_right (le_of_not_gt h)]
  rw [Test.terminal_integral _ I A _ ht.1 (Set.right_mem_Icc.mpr ht.2),mul_zero,add_zero]
  have hi := income_integrable G I N A ht s
  change (∫ u in t..1, income G I N A t s u) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.mono_set
    (show uIcc t s ⊆ uIcc t 1 from by
      rw [uIcc_of_le hs.1.le,uIcc_of_le ht.2]; exact Set.Icc_subset_Icc le_rfl hs.2))
    (hi.mono_set (by
      rw [uIcc_of_le hs.2,uIcc_of_le ht.2]; exact Set.Icc_subset_Icc hs.1.le le_rfl)),
    he,after_eq G I N A ht hs' hq,hp,add_assoc]

private lemma boundary_integrable (ht : t ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable
      (fun u ↦ alive G I N A t 1 u * max G.g.a (G.g.X (1-u))) volume t 1 := by
  have hh : Set.MapsTo (fun x ↦ 1-x) (uIcc t 1) (Icc (0:ℝ) 1) := by
    rw [uIcc_of_le ht.2]
    exact fun u hu ↦ ⟨sub_nonneg.mpr hu.2,sub_le_self _ (ht.1.trans hu.1)⟩
  exact ((alive_ac G I N A ht 1).continuousOn.mul (continuousOn_const.sup
    (G.g.alone_equation.2.comp (continuousOn_const.sub continuousOn_id) hh))).intervalIntegrable

private lemma primitive_income (ht : t ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun s ↦ ∫ u in t..s, income G I N A t 1 u) volume t 1 :=
  ((income_integrable G I N A ht 1).absolutelyContinuousOnInterval_intervalIntegral
    Set.left_mem_uIcc).continuousOn.intervalIntegrable

theorem boundary_integral (ht : t ∈ Icc (0:ℝ) 1) (hq : positiveQuiet G I N A t) :
    (∫ s in t..1, boundaryValue G I N A t s) =
      G.g.weighted (1-t) + ∫ u in t..1, beforeError G I N A t u := by
  have hi := income_integrable G I N A ht 1
  have hb := boundary_integrable G I N A ht
  unfold boundaryValue
  rw [intervalIntegral.integral_add (primitive_income G I N A ht) hb, triangular hi,
    ← intervalIntegral.integral_add
      (hi.continuousOn_mul (show ContinuousOn (fun x : ℝ ↦ 1-x) (uIcc t 1) by fun_prop)) hb]
  exact before_sure G.g ht (fun _ _ ↦ date_interval ht ((fixedTest G N 1).rate_integrable I _))
    (fun _ _ ↦ date_interval ht ((fixedTest G N 1).payment_integrable I _))
      (hq 1 (Set.right_mem_Icc.mpr ht.2))

theorem afterError_integrable (ht : t ∈ Icc (0:ℝ) 1) (hq : positiveQuiet G I N A t) :
    IntervalIntegrable (afterError G I N A t) volume t 1 := by
  have hi : IntervalIntegrable (boundaryValue G I N A t) volume t 1 :=
    (primitive_income G I N A ht).add (boundary_integrable G I N A ht)
  refine ((date_interval ht (fixedReward_integrable G I N A t)).sub hi).congr ?_
  rw [uIoc_of_le ht.2]
  intro s hs
  dsimp
  rw [fixedReward_split G I N A ht hs hq,add_sub_cancel_left]

/-- The integral in the pending case is unnormalized. The first term
is exactly (1-t)Y(1-t), including the zero-length endpoint. -/
theorem pending_reward (ht : t ∈ Icc (0:ℝ) 1) (hq : positiveQuiet G I N A t) :
    (∫ s in t..1, fixedReward G I N A t s) =
      G.g.weighted (1-t) + (∫ u in t..1, beforeError G I N A t u) +
        ∫ s in t..1, afterError G I N A t s := by
  have hi : IntervalIntegrable (boundaryValue G I N A t) volume t 1 :=
    (primitive_income G I N A ht).add (boundary_integrable G I N A ht)
  rw [← boundary_integral G I N A ht hq,← intervalIntegral.integral_add hi
    (afterError_integrable G I N A ht hq)]
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le ht.2]
  exact ae_of_all _ fun s hs ↦ fixedReward_split G I N A ht hs hq

theorem excess_integrable (ht : t ∈ Icc (0:ℝ) 1) (hq : positiveQuiet G I N A t)
    (hs : s ∈ Icc t 1) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable (fun u ↦ alive G I N A t s u * excess G I N A t s u (f (1-u)))
      volume t 1 := by
  let q := fixedTest G N s
  have hm : Set.MapsTo (fun u ↦ 1-u) (uIcc t 1) (Icc (0:ℝ) 1) := by
    rw [uIcc_of_le ht.2]
    exact fun u hu ↦ ⟨sub_nonneg.mpr hu.2,sub_le_self _ (ht.1.trans hu.1)⟩
  have hc := hf.comp (continuousOn_const.sub continuousOn_id) hm
  have ha (i) (_ : i ∈ A) := date_interval ht (q.rate_integrable I i)
  have hi := survival_hazard_integrable ht.2 ha ha (hq s hs)
  have hw := survival_hazard_integrable ht.2 ha
    (fun i _ ↦ date_interval ht (q.payment_integrable I i)) (hq s hs)
  have hg := ((alive_ac G I N A ht s).continuousOn.mul
    (G.g.growth_continuous.comp_continuousOn hc)).intervalIntegrable (μ := volume)
  refine ((hw.sub (hi.mul_continuousOn hc)).sub hg).congr ?_
  intro x _
  simp only [Function.comp_apply,Pi.sub_apply,Pi.mul_apply,id_eq,alive,excess,
    RunningGame.discrepancy,q]
  ring

theorem beforeError_integrable (ht : t ∈ Icc (0:ℝ) 1) (hq : positiveQuiet G I N A t) :
    IntervalIntegrable (beforeError G I N A t) volume t 1 := by
  have h := excess_integrable G I N A ht hq (Set.right_mem_Icc.mpr ht.2) G.g.Y_continuous
  refine (h.continuousOn_mul (show ContinuousOn (fun x : ℝ ↦ 1-x) (uIcc t 1) by
    fun_prop)).congr fun u _ ↦ ?_
  exact (mul_assoc _ _ _).symm

/-- The unobserved-count mean. When the sure label is pending, average over
its independent uniform date in the remaining interval. -/
def suffixMean (t : ℝ) (u : Bool) :=
  if u then (∫ s in t..1, fixedReward G I N A t s) / (1-t)
  else fixedReward G I N A t t


section Bounds
variable {K : ℝ} (ht : t ∈ Set.Ico (0:ℝ) 1) (hK : 0 ≤ K)
    (herr : ∀ s ∈ Icc t 1, ∀ u ∈ Icc t 1,
      |excess G I N A t s u (threshold G.g s u)| ≤ K)
include ht hK herr

omit hK in
private lemma post_error_bound (hs : s ∈ Icc t 1) :
    |∫ u in s..1, alive G I N A t s u * excess G I N A t s u (G.g.X (1-u))| ≤ K*(1-s) := by
  rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hs.2)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le hs.2]
  intro u hu
  have hu' : u ∈ Icc t 1 := ⟨hs.1.trans hu.1.le,hu.2⟩
  have hp := alive_mem G I N A (Set.Ico_subset_Icc_self ht) s hu'
  have he := herr s hs u hu'
  rw [threshold,ite_eq_right hu.1.not_ge] at he
  rw [norm_mul,Real.norm_of_nonneg hp.1,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) hp.2).trans he

/-- Uniform even as t approaches one. The two pending terms each cost at
most K times half the remaining length. -/
theorem suffixMean_error (hq : positiveQuiet G I N A t) (b : Bool) :
    |suffixMean G I N A t b - curve G b (1-t)| ≤ K := by
  have ht' := Set.Ico_subset_Icc_self ht
  have ht1 : 0 < 1-t := sub_pos.mpr ht.2
  have hk : K*(1-t) ≤ K := mul_le_of_le_one_right hK (sub_le_self _ ht.1)
  cases b
  · change |fixedReward G I N A t t - G.g.X (1-t)| ≤ K
    rw [post_reward G I N A ht' hq,add_sub_cancel_left]
    exact (post_error_bound G I N A ht herr (Set.left_mem_Icc.mpr ht.2.le)).trans hk
  have ha : |(∫ s in t..1, afterError G I N A t s) / (1-t)| ≤ K*((1-t)/2) := by
    apply weighted_error ht.2 (afterError_integrable G I N A ht' hq)
    intro s hs
    unfold afterError
    split
    · rw [abs_zero]
      exact mul_nonneg hK (sub_nonneg.mpr hs.2)
    exact post_error_bound G I N A ht herr hs
  have hb : |(∫ u in t..1, beforeError G I N A t u) / (1-t)| ≤ K*((1-t)/2) := by
    apply weighted_error ht.2 (beforeError_integrable G I N A ht' hq)
    intro u hu
    have hs : 1 ∈ Icc t (1:ℝ) := Set.right_mem_Icc.mpr ht.2.le
    have he := herr 1 hs u hu
    rw [threshold,ite_eq_left hu.2] at he
    have hp := alive_mem G I N A ht' 1 hu
    rw [beforeError,mul_assoc,abs_mul,abs_mul,abs_of_nonneg hp.1,
      abs_of_nonneg (sub_nonneg.mpr hu.2),mul_comm K]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) hp.2).trans he)
      (sub_nonneg.mpr hu.2)
  change |(∫ s in t..1, fixedReward G I N A t s)/(1-t) - G.g.Y (1-t)| ≤ K
  rw [pending_reward G I N A ht' hq,G.g.weighted_eq ht1,add_div,add_div,
    mul_div_cancel_right₀ _ ht1.ne',add_assoc,add_sub_cancel_left]
  refine (abs_add_le _ _).trans ((add_le_add hb ha).trans ?_)
  linarith

end Bounds

/-- Survival-weighted discrepancy, cut off strictly after the sure event
on paths where the sure price is accepted. -/
def correction (s u : ℝ) :=
  if s < u ∧ G.g.X (1-s) < G.g.a then 0
  else alive G I N A 0 s u * excess G I N A 0 s u (threshold G.g s u)

private def untilSure (u : ℝ) :=
  alive G I N A 0 1 u * excess G I N A 0 1 u (G.g.Y (1-u))

private lemma split_correction (hq : positiveQuiet G I N A 0) (hs : s ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (correction G I N A s) volume 0 1 ∧
    (∫ u in (0:ℝ)..1, correction G I N A s u) =
      (∫ u in (0:ℝ)..s, untilSure G I N A u) + afterError G I N A 0 s := by
  have ht : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have he : Set.EqOn (untilSure G I N A) (correction G I N A s) (Set.uIoc 0 s) := by
    rw [uIoc_of_le hs.1]
    intro u hu
    have hu' := Set.Ioc_subset_Icc_self hu
    simp [untilSure,correction,hu.2.not_gt,alive_pre G I N A hs hu',threshold,hu.2,
      excess_pre G I N A hs hu']
  have hpre : IntervalIntegrable (correction G I N A s) volume 0 s :=
    ((excess_integrable G I N A ht hq h1 G.g.Y_continuous).mono_set (by
      rw [uIcc_of_le hs.1,uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc le_rfl hs.2)).congr he
  let F u := if G.g.X (1-s) < G.g.a then 0 else
    alive G I N A 0 s u * excess G I N A 0 s u (G.g.X (1-u))
  have hf : IntervalIntegrable F volume s 1 := by
    by_cases h : G.g.X (1-s) < G.g.a
    · simp [F,h]
    simp only [F,h,↓reduceIte]
    exact (excess_integrable G I N A ht hq hs G.g.alone_equation.2).mono_set (by
      rw [uIcc_of_le hs.2,uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc hs.1 le_rfl)
  have he' : Set.EqOn F (correction G I N A s) (Set.uIoc s 1) := by
    rw [uIoc_of_le hs.2]
    intro u hu
    simp [F,correction,hu.1,threshold,hu.1.not_ge]
  have hpost := hf.congr he'
  refine ⟨hpre.trans hpost,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hpre hpost]
  have hu : (∫ u in (0:ℝ)..s, correction G I N A s u) =
      ∫ u in (0:ℝ)..s, untilSure G I N A u :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun u h ↦ (he h).symm)
  have hv : (∫ u in s..1, correction G I N A s u) = ∫ u in s..1, F u :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun u h ↦ (he' h).symm)
  rw [hu,hv]
  by_cases h : G.g.X (1-s) < G.g.a <;> simp [afterError,F,h]

theorem correction_integrable (hq : positiveQuiet G I N A 0) (hs : s ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (correction G I N A s) volume 0 1 :=
  (split_correction G I N A hq hs).1

theorem correction_integral (hq : positiveQuiet G I N A 0) :
    IntervalIntegrable (fun s ↦ ∫ u in (0:ℝ)..1, correction G I N A s u) volume 0 1 ∧
    (∫ s in (0:ℝ)..1, ∫ u in (0:ℝ)..1, correction G I N A s u) =
      (∫ u in (0:ℝ)..1, beforeError G I N A 0 u) + ∫ s in (0:ℝ)..1, afterError G I N A 0 s := by
  have ht : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hi : IntervalIntegrable (untilSure G I N A) volume 0 1 :=
    excess_integrable G I N A ht hq ⟨zero_le_one,le_rfl⟩ G.g.Y_continuous
  have hpre := (hi.absolutelyContinuousOnInterval_intervalIntegral
    Set.left_mem_uIcc).continuousOn.intervalIntegrable (μ := volume)
  have hpost := afterError_integrable G I N A ht hq
  have he : Set.EqOn (fun s ↦ (∫ u in (0:ℝ)..s, untilSure G I N A u) + afterError G I N A 0 s)
      (fun s ↦ ∫ u in (0:ℝ)..1, correction G I N A s u) (Set.uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun _ hs ↦ (split_correction G I N A hq hs).2.symm
  refine ⟨(hpre.add hpost).congr (he.mono Set.uIoc_subset_uIcc),?_⟩
  rw [← intervalIntegral.integral_congr he,intervalIntegral.integral_add hpre hpost,
    triangular hi]
  simp only [untilSure,beforeError,mul_assoc]

/-- Exact finite identity with no continuous-game optimality assumption. -/
theorem reference_correction {m N : ℕ} (D : Pools n m N) (hN : 0 < N)
    (hb : G.cap < prize G N) (hq : positiveQuiet G (unrounded G D hN hb) N (D.R ∪ D.Z) 0) :
    let I := unrounded G D hN hb
    timedReward I (reference G D) =
      G.g.online + ∫ s in (0:ℝ)..1, ∫ u in (0:ℝ)..1, correction G I N (D.R ∪ D.Z) s u := by
  let J := unrounded G D hN hb
  have ht : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have he := pending_reward G J N (D.R ∪ D.Z) ht hq
  rw [sub_zero,G.g.weighted_eq zero_lt_one,mul_one,add_assoc,
    ← (correction_integral G J N (D.R ∪ D.Z) hq).2,
    intervalIntegral.integral_of_le zero_le_one] at he
  exact (reference_average G D hN hb).2.trans he

end ProphetSeparation.WidthBarrier

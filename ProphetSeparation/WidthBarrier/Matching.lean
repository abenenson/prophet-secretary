module

public import ProphetSeparation.WidthBarrier.Model
public import ProphetSeparation.WidthBarrier.Schedule
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Removing a hidden matching

`pending_charge` bounds the centered contribution of a designated set, without
conditioning on survival. The same estimate controls a uniform pool of partners.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WidthBarrier

open MeasureTheory ProbabilityTheory Real Finset
open scoped BigOperators

variable {n : ℕ}

/-- The fresh clock coordinates in an experiment with a fixed current observation. -/
def dates (n : ℕ) : Measure (Draw n) :=
  Measure.pi fun _ ↦ volume.restrict (Set.Ioc 0 1)

/-- A pending offer has a clock later than the current observation time. -/
def pending (t : ℝ) (i : Fin n) (x : Draw n) : ℝ := if t < x i then 1 else 0

/-- Number of pending labels in the given set. -/
def pendingCount (t : ℝ) (A : Finset (Fin n)) (x : Draw n) : ℝ :=
  ∑ i ∈ A, pending t i x


private abbrev uniform : Measure ℝ := volume.restrict (Set.Ioc 0 1)

private instance : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform, Real.volume_Ioc]

instance : IsProbabilityMeasure (dates n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ uniform))

private def after (t v : ℝ) : ℝ := if t < v then 1 else 0

private lemma after_meas (t : ℝ) : Measurable (after t) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const

/-- A single pending indicator is square-integrable. -/
theorem pending_mem (t : ℝ) (i : Fin n) : MemLp (pending t i) 2 (dates n) := by
  apply MemLp.of_bound ((after_meas t).comp (measurable_pi_apply i)).aestronglyMeasurable 1
  exact ae_of_all _ fun x ↦ by simp only [Function.comp_apply, after]; split <;> simp

private lemma pending_mean {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    (∫ x, pending t i x ∂dates n) = 1 - t := by
  have he : pending t i = fun x ↦ (Set.Ioi t).indicator (1 : ℝ → ℝ) (x i) := by
    funext x
    simp [pending, Set.indicator]
  have hm := measurePreserving_eval (fun _ : Fin n ↦ uniform) i
  rw [he]
  have hi := integral_map (μ := Measure.pi fun _ : Fin n ↦ uniform) hm.measurable.aemeasurable
    (f := (Set.Ioi t).indicator (1 : ℝ → ℝ))
    ((measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable)
  rw [hm.map_eq, integral_indicator_one measurableSet_Ioi] at hi
  refine hi.symm.trans ?_
  have hu : Set.Ioi t ∩ Set.Ioc 0 1 = Set.Ioc t 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun h ↦ ⟨h.1,h.2.2⟩, fun h ↦ ⟨h.1,ht.1.trans_lt h.1,h.2⟩⟩
  rw [Measure.real, uniform, Measure.restrict_apply measurableSet_Ioi, hu, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]

private lemma count_mem (t : ℝ) (A : Finset (Fin n)) : MemLp (pendingCount t A) 2 (dates n) :=
  memLp_finsetSum A fun i _ ↦ pending_mem t i

/-- Before observing survival, the pending count has its binomial mean. -/
theorem count_mean {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (A : Finset (Fin n)) :
    (∫ x, pendingCount t A x ∂dates n) = A.card * (1 - t) := by
  unfold pendingCount
  rw [integral_finsetSum _ (fun i _ ↦ (pending_mem t i).integrable (by norm_num))]
  simp [pending_mean ht, mul_sub]

/-- Independent clocks give a variance bound uniform in the observation time. -/
theorem count_variance (t : ℝ) (A : Finset (Fin n)) :
    variance (pendingCount t A) (dates n) ≤ A.card / (4 : ℝ) := by
  have hd : iIndepFun (pending (n := n) t) (dates n) :=
    iIndepFun_pi (μ := fun _ : Fin n ↦ uniform) (X := fun _ ↦ after t)
      (fun _ ↦ (after_meas t).aemeasurable)
  have he : pendingCount t A = ∑ i ∈ A, pending t i := by ext; simp [pendingCount]
  rw [he, IndepFun.variance_sum (fun i _ ↦ pending_mem t i)
    (fun _ _ _ _ h ↦ hd.indepFun h)]
  calc
    _ ≤ ∑ _i ∈ A, ((1 - 0) / (2 : ℝ)) ^ 2 := by
      refine sum_le_sum fun i _ ↦ variance_le_sq_of_bounded ?_ (pending_mem t i).aemeasurable
      exact ae_of_all _ fun x ↦ by simp only [pending]; split <;> simp
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- A bounded survival-weighted test can correlate with a designated pending
count by at most half the square root of the size of the set. -/
theorem pending_charge {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (A : Finset (Fin n))
    (f : Draw n → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |∫ x, f x * (pendingCount t A x - A.card * (1 - t)) ∂dates n| ≤ √(A.card : ℝ) / 2 := by
  let g (x : Draw n) := pendingCount t A x - A.card * (1 - t)
  have hg : MemLp g 2 (dates n) := (count_mem t A).sub (memLp_const _)
  have hab : MemLp (fun x ↦ |g x|) 2 (dates n) := hg.norm
  have hvar := count_variance t A
  rw [variance_eq_integral (count_mem t A).aemeasurable, count_mean ht] at hvar
  have hs := variance_nonneg (fun x ↦ |g x|) (dates n)
  rw [variance_eq_sub hab] at hs
  simp only [Pi.pow_apply, sq_abs] at hs
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ x, |g x| ∂dates n := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (hab.integrable (by norm_num)) (ae_of_all _ fun x ↦ ?_)
      change |f x * g x| ≤ |g x|
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hf _)
    _ ≤ _ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [div_pow, sq_sqrt (by positivity)]
      norm_num
      exact (sub_nonneg.mp hs).trans hvar

-- A fixed special label is matched to a uniform pool member. The injection is
-- external to the controller, so the same function g is used for every matching.
private lemma uniform_image {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    [Nonempty (α ↪ β)] (i : α) (g : β → ℝ) :
    (𝔼 e : α ↪ β, g (e i)) = (∑ b, g b) / Fintype.card β := by
  classical
  let p (b : β) := 𝔼 e : α ↪ β, if e i = b then (1 : ℝ) else 0
  have same (b c : β) : p b = p c := by
    apply Fintype.expect_equiv (Equiv.embeddingCongr (Equiv.refl α) (Equiv.swap b c))
    intro e
    change (if e i = b then (1 : ℝ) else 0) = if Equiv.swap b c (e i) = c then 1 else 0
    simp [Equiv.swap_apply_eq_iff]
  have mass : ∑ b, p b = 1 := by
    unfold p
    rw [← expect_sum_comm]
    simp
  have pp (b : β) : p b = 1 / Fintype.card β := by
    have : Nonempty β := ⟨(Classical.choice ‹Nonempty (α ↪ β)›) i⟩
    rw [← mass]
    simp_rw [fun c ↦ same c b]
    rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp
  calc
    _ = 𝔼 e : α ↪ β, ∑ b, (if e i = b then (1 : ℝ) else 0) * g b := by simp
    _ = ∑ b, p b * g b := by rw [expect_sum_comm]; simp only [p, expect_mul]
    _ = _ := by simp_rw [pp]; rw [← mul_sum]; ring

private lemma remove_injection (A B : Finset (Fin n)) (hAB : A.card ≤ B.card)
    (hB : 0 < B.card) (g : Fin n → ℝ) {L : ℝ}
    (hpool : |∑ i ∈ B, g i| ≤ √(B.card : ℝ) / 2)
    (hpair : ∀ e : A ↪ B, |∑ i : A, (g i - g (e i))| ≤ L) :
    |∑ i ∈ A, g i| ≤ L + A.card / (2 * √(B.card : ℝ)) := by
  have : Nonempty (A ↪ B) := Function.Embedding.nonempty_of_card_le (by simpa using hAB)
  have hav : |𝔼 e : A ↪ B, ∑ i : A, (g i - g (e i))| ≤ L :=
    (abs_expect_le _ _).trans (expect_le univ_nonempty (fun e _ ↦ hpair e))
  have he (i : A) : (𝔼 e : A ↪ B, g (e i)) = (∑ b ∈ B, g b) / B.card := by
    simpa only [sum_coe_sort, Fintype.card_coe] using uniform_image i (fun b : B ↦ g b)
  rw [expect_sum_comm] at hav
  simp only [expect_sub_distrib, expect_const univ_nonempty, he, sum_sub_distrib,
    sum_coe_sort, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at hav
  have hb : 0 < (B.card : ℝ) := by exact_mod_cast hB
  have ht := abs_sub_le (∑ i ∈ A, g i) (A.card * ((∑ b ∈ B, g b) / B.card)) 0
  simp only [sub_zero] at ht
  refine ht.trans ?_
  refine add_le_add hav ?_
  rw [abs_mul, abs_div, abs_of_pos hb, abs_of_nonneg (Nat.cast_nonneg _)]
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpool hb.le)
    (Nat.cast_nonneg A.card))
  apply le_of_eq
  field_simp
  rw [sq_sqrt hb.le]


/-- Difference of the number of pending undesignated special
labels and the number of pending partners, for a fixed injection. -/
def pairDifference {A B : Finset (Fin n)} (e : A ↪ B) (t : ℝ) (x : Draw n) : ℝ :=
  ∑ i : A, (pending t i x - pending t (e i) x)

/-- Average away the hidden injection. The test is a function of the original
experiment alone. Its possible dependence on all pool clocks is unrestricted. -/
theorem unmatch {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (A B D : Finset (Fin n))
    (hAD : Disjoint A D) (hAB : A.card ≤ B.card) (hB : 0 < B.card)
    (f : Draw n → ℝ) (hm : AEStronglyMeasurable f (dates n)) (hf : ∀ x, |f x| ≤ 1)
    {L : ℝ} (hpair : ∀ e : A ↪ B, |∫ x, f x * pairDifference e t x ∂dates n| ≤ L) :
    |∫ x, f x * (pendingCount t (A ∪ D) x - (A ∪ D).card * (1 - t)) ∂dates n| ≤
      √(D.card : ℝ) / 2 + L + A.card / (2 * √(B.card : ℝ)) := by
  let u (i : Fin n) (x : Draw n) := f x * (pending t i x - (1 - t))
  have hfm : MemLp f 2 (dates n) :=
    MemLp.of_bound hm 1 (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hf x)
  have hi (i) : Integrable (u i) (dates n) :=
    hfm.integrable_mul ((pending_mem t i).sub (memLp_const _))
  let g (i : Fin n) := ∫ x, u i x ∂dates n
  have he (U : Finset (Fin n)) : (∑ i ∈ U, g i) =
      ∫ x, f x * (pendingCount t U x - U.card * (1 - t)) ∂dates n := by
    unfold g
    rw [← integral_finsetSum U (fun i _ ↦ hi i)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [u, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, pendingCount]
    ring
  have hd := pending_charge ht D f hf
  have hb := pending_charge ht B f hf
  rw [← he] at hd hb ⊢
  have hu := remove_injection A B hAB hB g hb (L := L) (by
    intro e
    have eq (i : A) : g i - g (e i) = ∫ x, u i x - u (e i) x ∂dates n :=
      (integral_sub (hi _) (hi _)).symm
    simp_rw [eq]
    rw [← integral_finsetSum _ (f := fun (i : A) x ↦ u i x - u (e i) x)
      (fun i _ ↦ (hi i).sub (hi (e i)))]
    simpa only [pairDifference, mul_sum, u, ← mul_sub, sub_sub_sub_cancel_right] using hpair e)
  rw [sum_union hAD]
  exact (abs_add_le _ _).trans (by linarith)

end ProphetSeparation.WidthBarrier

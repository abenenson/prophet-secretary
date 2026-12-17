module

public import ProphetSeparation.WidthBarrier.Orbit
public import ProphetSeparation.WidthBarrier.Observations
public import ProphetSeparation.WidthBarrier.CountMoments
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Regret on a strip of sure dates

`sure_strip` bounds the loss in predicting which side of half the pending count
falls on. We resample the sure date, compare with the fair count on the same clocks,
and apply the hidden matching estimate before averaging over the date.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Online

open WidthBarrier MeasureTheory Real Finset ProbabilityTheory

variable {n m N k S : ℕ}

/-- Signed excess of pending over departed labels at the midpoint. -/
private def excess (A : Finset (Fin n)) (x : Draw n) :=
  2 * pendingCount (1/2) A x - A.card

private lemma excess_int (A : Finset (Fin n)) (g : ℝ → ℝ) :
    Integrable (fun x ↦ g (excess A x)) (dates n) := by
  simpa only [excess, pendingSet_card] using
    integrable_counts (1/2) A A (fun i _ ↦ g (2 * (i:ℝ) - A.card))

private lemma count_int (t : ℝ) (A : Finset (Fin n)) :
    Integrable (pendingCount t A) (dates n) :=
  (show MemLp (pendingCount t A) 2 (dates n) from
    memLp_finsetSum _ fun i _ ↦ pending_mem t i).integrable (by norm_num)

private lemma excess_mean (A : Finset (Fin n)) : (∫ x, excess A x ∂dates n) = 0 := by
  unfold excess
  rw [integral_sub ((count_int _ _).const_mul _) (integrable_const _), integral_const_mul,
    count_mean (by norm_num : (1/2:ℝ) ∈ Set.Icc 0 1), integral_const, probReal_univ, one_smul]
  ring

private lemma fresh_sign {A : Finset (Fin n)} {i : Fin n} (hi : i ∉ A)
    (g : ℝ → ℝ) (hg : Measurable g) :
    Integrable (fun x ↦ g (excess A x) * excess {i} x) (dates n) ∧
    (∫ x, g (excess A x) * excess {i} x ∂dates n) = 0 := by
  constructor
  · simpa only [excess, pendingSet_card] using integrable_counts (1/2) A {i}
      (fun a b ↦ g (2 * (a:ℝ) - A.card) * (2 * (b:ℝ) - ({i} : Finset _).card))
  have hd : iIndepFun (pending (n := n) (1/2)) (dates n) :=
    iIndepFun_pi (μ := fun _ : Fin n ↦ dateLaw)
      (X := fun _ v ↦ if 1/2 < v then (1:ℝ) else 0)
      (fun _ ↦ (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const).aemeasurable)
  have h : IndepFun (pendingCount (1/2) A) (pendingCount (1/2) {i}) (dates n) := by
    have e : pendingCount (1/2) A = ∑ j ∈ A, pending (1/2) j := by ext; simp [pendingCount]
    rw [e, show pendingCount (1/2) {i} = pending (1/2) i by ext; simp [pendingCount]]
    exact hd.indepFun_finsetSum_of_notMem (fun j ↦
      Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply j))
        measurable_const measurable_const) hi
  have hh : IndepFun (fun x ↦ g (excess A x)) (excess {i}) (dates n) :=
    h.comp (show Measurable fun v : ℝ ↦ g (2*v - A.card) by fun_prop)
      (show Measurable fun v : ℝ ↦ 2*v - ({i} : Finset _).card by fun_prop)
  rw [hh.integral_fun_mul_eq_mul_integral (excess_int A g).aestronglyMeasurable
    (excess_int {i} id).aestronglyMeasurable, excess_mean, mul_zero]

private lemma fair_moments (A : Finset (Fin n)) :
    (∫ x, excess A x ^ 2 ∂dates n) = A.card ∧
    (∫ x, excess A x ^ 4 ∂dates n) ≤ 3 * (A.card:ℝ)^2 := by
  induction A using Finset.induction_on with
  | empty => simp [excess, pendingCount]
  | @insert i A hi ih =>
    have he (x) : excess (insert i A) x = excess A x + excess {i} x := by
      simp [excess, pendingCount, hi]
      ring
    have hy (x : Draw n) : excess {i} x = 1 ∨ excess {i} x = -1 := by
      simp only [excess, pendingCount, pending, sum_singleton, card_singleton, Nat.cast_one]
      split <;> norm_num
    have h2 := excess_int A (· ^ 2)
    have h4 := excess_int A (· ^ 4)
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    constructor
    · obtain ⟨hi2, e2⟩ := fresh_sign hi (fun v ↦ 2*v) (by fun_prop)
      have eq (x) : excess (insert i A) x ^ 2 =
          excess A x ^ 2 + 2 * excess A x * excess {i} x + 1 := by
        rw [he]
        rcases hy x with h | h <;> rw [h] <;> ring
      simp_rw [eq]
      rw [integral_add (show Integrable (fun x ↦ excess A x ^ 2 +
        2 * excess A x * excess {i} x) (dates n) from h2.add hi2) (integrable_const _),
        integral_add h2 hi2, integral_const, probReal_univ, one_smul, ih.1, e2, add_zero]
    · obtain ⟨hi4, e4⟩ := fresh_sign hi (fun v ↦ 4*v^3 + 4*v) (by fun_prop)
      have eq (x) : excess (insert i A) x ^ 4 =
          excess A x ^ 4 + 6 * excess A x ^ 2 +
            ((4 * excess A x ^ 3 + 4 * excess A x) * excess {i} x + 1) := by
        rw [he]
        rcases hy x with h | h <;> rw [h] <;> ring
      simp_rw [eq]
      have ha : Integrable (fun x ↦ excess A x ^ 4 + 6 * excess A x ^ 2) (dates n) :=
        h4.add (h2.const_mul _)
      rw [integral_add ha (by exact hi4.add (integrable_const _)),
        integral_add h4 (h2.const_mul _), integral_add hi4 (integrable_const _),
        integral_const, probReal_univ, one_smul, integral_const_mul, ih.1, e4]
      linarith [ih.2]

-- A pointwise form of the second/fourth moment interpolation.
private lemma interpolate (a x : ℝ) (ha : 0 ≤ a) :
    12 * a * x^2 ≤ x^4 + 16 * a * √a * |x| := by
  have h := mul_nonneg (mul_nonneg (abs_nonneg x) (show 0 ≤ |x| + 4 * √a by positivity))
    (sq_nonneg (|x| - 2 * √a))
  generalize he : |x| = y at *
  have ey : y^2 = x^2 := he ▸ sq_abs x
  have es := sq_sqrt ha
  linarith only [h, congrArg (fun v : ℝ ↦ v^2) ey,
    congrArg (fun v : ℝ ↦ v * y^2) es, congrArg (fun v : ℝ ↦ a * v) ey,
    congrArg (fun v : ℝ ↦ v * √a * y) es]

private def positive (t : ℝ) (R : Finset (Fin n)) (x : Draw n) :=
  max (pendingCount t R x - (R.card:ℝ)/2) 0

private lemma positive_int (t : ℝ) (R : Finset (Fin n)) :
    Integrable (positive t R) (dates n) := by
  unfold positive
  simpa only [pendingSet_card] using
    integrable_counts t R R (fun i _ ↦ max ((i:ℝ) - R.card / 2) 0)

private lemma midpoint (R : Finset (Fin n)) (hm : 0 < R.card) :
    √(R.card:ℝ) / 8 ≤ ∫ x, positive (1/2) R x ∂dates n := by
  let a := (R.card:ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hi := excess_int R (· ^ 4)
  have hj := excess_int R (fun v ↦ |v|)
  have h := integral_mono ((excess_int R (· ^ 2)).const_mul (12*a))
    (hi.add (hj.const_mul (16*a*√a))) (fun x ↦ interpolate _ (excess R x) ha.le)
  rw [integral_const_mul, integral_add' hi (hj.const_mul _), integral_const_mul,
    (fair_moments R).1] at h
  have hab : √a/2 ≤ ∫ x, |excess R x| ∂dates n := by
    apply le_of_mul_le_mul_left _ (show 0 < 16*a*√a by positivity)
    rw [show 16*a*√a * (√a/2) = 8*a^2 by
      rw [show 16*a*√a * (√a/2) = 8*a*(√a)^2 by ring, sq_sqrt ha.le]; ring]
    unfold a at *
    linarith only [h, (fair_moments R).2, sq_nonneg (R.card:ℝ)]
  have e (x) : positive (1/2) R x = (|excess R x| + excess R x) / 4 := by
    unfold positive excess
    rcases le_total (pendingCount (1/2) R x - R.card / (2:ℝ)) 0 with hl | hl
    · rw [max_eq_right hl, abs_of_nonpos (by linarith)]
      ring
    rw [max_eq_left hl, abs_of_nonneg (by linarith)]
    ring
  simp_rw [e]
  have hi' : Integrable (excess R) (dates n) := excess_int R id
  rw [integral_div, integral_add hj hi', excess_mean]
  unfold a at hab
  linarith

private lemma fewer {s t : ℝ} (h : s ≤ t) (R : Finset (Fin n)) (x : Draw n) :
    pendingCount t R x ≤ pendingCount s R x := by
  refine sum_le_sum fun i _ ↦ ?_
  unfold pending
  split_ifs <;> norm_num
  grind

private lemma positive_lower (R : Finset (Fin n)) (hm : 0 < R.card)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hw : (R.card:ℝ) * (t - 1/2) ≤ √(R.card:ℝ)/100) :
    √(R.card:ℝ)/8 - √(R.card:ℝ)/100 ≤ ∫ x, positive t R x ∂dates n := by
  have h := midpoint R hm
  rcases le_total t (1/2) with he | he
  · refine (sub_le_self _ (by positivity)).trans (h.trans ?_)
    exact integral_mono (positive_int _ _) (positive_int _ _) fun x ↦
      max_le_max (sub_le_sub (fewer he R x) le_rfl) le_rfl
  have bound (x : Draw n) : positive (1/2) R x ≤
      positive t R x + (pendingCount (1/2) R x - pendingCount t R x) := by
    unfold positive
    have := fewer he R x
    exact max_le (by linarith [le_max_left (pendingCount t R x - (R.card:ℝ)/2) 0])
      (by linarith [le_max_right (pendingCount t R x - (R.card:ℝ)/2) 0])
  have h' := h.trans (integral_mono (positive_int _ _)
    ((positive_int t R).add ((count_int (1/2) R).sub (count_int t R))) bound)
  rw [integral_add' (positive_int t R) ((count_int _ _).sub (count_int _ _)),
    integral_sub' (count_int _ _) (count_int _ _), count_mean ht,
    count_mean (by norm_num : (1/2:ℝ) ∈ Set.Icc 0 1)] at h'
  linarith

private lemma small_program (hm : 2 ≤ m)
    (hs : log ((S:ℝ)+1) ≤ (Nat.log 2 m:ℝ)/7200) (P : Program m (S+1)) :
    (∑ i, |P.corr i|) ≤ √(m:ℝ)/30 := by
  have hj : 0 < (Nat.log 2 m : ℝ) := by exact_mod_cast Nat.log_pos (by decide : 1 < 2) hm
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ hj
  refine (predictor P).trans ?_
  rw [div_pow, sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m)]

private lemma small_match (hm : 2 ≤ m) (hN : 901*m ≤ N) (hk : 900*k ≤ m) :
    √(k:ℝ)/2 + (√(m:ℝ)/30)/2 + m / (2 * √((N+1-k-1 : ℕ) : ℝ)) ≤ √(m:ℝ)/20 := by
  have h1 : √(k:ℝ) ≤ √(m:ℝ)/30 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity), div_pow, sq_sqrt (by positivity)]
    linarith [show 900 * (k:ℝ) ≤ m by exact_mod_cast hk]
  have h2 : 30 * √(m:ℝ) ≤ √((N+1-k-1 : ℕ) : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    exact_mod_cast (show 30^2*m ≤ N+1-k-1 by norm_num; omega)
  have h3 : (m:ℝ) / (2 * √((N+1-k-1 : ℕ) : ℝ)) ≤ √(m:ℝ)/60 := by
    have : 0 < N+1-k-1 := by omega
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left h2 (sqrt_nonneg (m:ℝ)),
      sq_sqrt (Nat.cast_nonneg m)]
  linarith

variable (R : Finset (Fin n)) (j : Fin n) (v : Draw n) (C : Controller n k S)

private def reject (t : ℝ) (x : Draw n) :=
  disagreement C none j true (Function.update x j t) v

private lemma reject_cases (t : ℝ) (x : Draw n) :
    reject j v C t x = 0 ∨ reject j v C t x = 1 := by
  unfold reject disagreement
  dsimp only
  split <;> simp

private lemma covariance (hm : 2 ≤ m) (hN : 901*m ≤ N) (Z : Finset (Fin n))
    (hR : R.card = m) (hZ : Z.card = N) (hd : Disjoint R Z) (hj : j ∉ R ∪ Z)
    (hk : 900*k ≤ m) (hs : log ((S:ℝ)+1) ≤ (Nat.log 2 m:ℝ)/7200)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, reject j v C t x * (pendingCount t R x - m * (1-t)) ∂dates n) ≤ √(m:ℝ)/20 := by
  have hp (x : Draw n) : plant {j} (fun _ ↦ t) x = Function.update x j t := by
    funext i
    by_cases h : i = j <;> simp [plant, h]
  have h := hidden_matching C none v hm (N := N+1) (by omega) (by omega) R Z hR.le
    (by omega) hd (by simp) (U := {j}) (w := fun _ ↦ t)
    (disjoint_singleton_right.mpr hj) (by rw [coe_singleton]; exact Set.injOn_singleton _ _)
    j (by simp) ht true
    (small_program hm hs)
  simp only [hp, hR] at h
  exact (le_abs_self _).trans (h.trans (small_match hm hN hk))

private def loss (x : Draw n) :=
  max (pendingCount (x j) R x - (R.card:ℝ)/2) 0 -
    disagreement C none j true x v * (pendingCount (x j) R x - (R.card:ℝ)/2)

private lemma loss_nn (x : Draw n) : 0 ≤ loss R j v C x := by
  unfold loss disagreement
  dsimp only
  split
  · rw [one_mul]
    exact sub_nonneg.mpr (le_max_left _ _)
  rw [zero_mul]
  exact sub_nonneg.mpr (le_max_right _ _)

private lemma loss_int : Integrable (loss R j v C) (dates n) := by
  have hm : Measurable (fun x : Draw n ↦ pendingCount (x j) R x) :=
    Finset.measurable_sum _ fun i _ ↦ Measurable.ite
      (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))
      measurable_const measurable_const
  have hd : Measurable (fun x ↦ disagreement C none j true x v) :=
    (disagreement_measurable C none j true).comp (measurable_id.prodMk measurable_const)
  have hl : Measurable (loss R j v C) := by unfold loss; fun_prop
  refine Integrable.of_bound hl.aestronglyMeasurable (R.card:ℝ) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (loss_nn _ _ _ _ _)]
  have h : pendingCount (x j) R x ≤ R.card := by
    rw [← pendingSet_card]
    exact Nat.cast_le.mpr (card_filter_le _ _)
  have h' : 0 ≤ pendingCount (x j) R x := by rw [← pendingSet_card]; positivity
  unfold loss disagreement
  dsimp only
  rw [sub_le_iff_le_add]
  split <;> apply max_le <;> linarith

private lemma plant_loss (hj : j ∉ R) (t : ℝ) (x : Draw n) :
    loss R j v C (Function.update x j t) =
      positive t R x - reject j v C t x * (pendingCount t R x - R.card / 2) := by
  have e : pendingCount t R (Function.update x j t) = pendingCount t R x := by
    exact sum_congr rfl fun i hi ↦ by simp [pending, ne_of_mem_of_not_mem hi hj]
  rw [loss, Function.update_self, e]
  rfl

private lemma fixed_date (hm : 2 ≤ m) (hN : 901*m ≤ N) (Z : Finset (Fin n))
    (hR : R.card = m) (hZ : Z.card = N) (hd : Disjoint R Z) (hj : j ∉ R ∪ Z)
    (hk : 900*k ≤ m) (hs : log ((S:ℝ)+1) ≤ (Nat.log 2 m:ℝ)/7200)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hl : (m:ℝ) * (1/2-t) ≤ √(m:ℝ)/100) (hu : (m:ℝ) * (t-1/2) ≤ √(m:ℝ)/100)
    (hi : Integrable (fun x ↦ loss R j v C (Function.update x j t)) (dates n)) :
    √(m:ℝ)/20 ≤ ∫ x, loss R j v C (Function.update x j t) ∂dates n := by
  have hm' : 0 < R.card := by omega
  have hpos := positive_lower R hm' ht (by rwa [hR])
  rw [hR] at hpos
  have hc := covariance R j v C hm hN Z hR hZ hd hj hk hs ht
  have hf : MemLp (reject j v C t) 2 (dates n) := by
    have hpair : Measurable (fun x : Draw n ↦ (Function.update x j t,v)) :=
      Measurable.prodMk measurable_update_left measurable_const
    have hmeas := (disagreement_measurable C none j true).comp hpair
    change Measurable (reject j v C t) at hmeas
    refine MemLp.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    rcases reject_cases j v C t x with h | h <;> simp [h]
  have hp : MemLp (pendingCount t R) 2 (dates n) :=
    memLp_finsetSum R fun i _ ↦ pending_mem _ _
  have hg : Integrable (fun x ↦ reject j v C t x * (pendingCount t R x - m * (1-t)))
      (dates n) := hf.integrable_mul (hp.sub (memLp_const _))
  have h := hpos.trans (integral_mono (positive_int t R)
    ((hi.add hg).add (integrable_const (√(m:ℝ)/100))) (fun x ↦ by
      simp only [Pi.add_apply, plant_loss R j v C (fun h ↦ hj (mem_union_left _ h)), hR]
      rcases reject_cases j v C t x with e | e <;> rw [e] <;>
        linarith only [hl, sqrt_nonneg (m:ℝ)]))
  rw [integral_add' (hi.add hg) (integrable_const _), integral_add' hi hg,
    integral_const, probReal_univ, one_smul] at h
  linarith only [h, hc, sqrt_nonneg (m:ℝ)]

private lemma average_strip (hm : 2 ≤ m) {g : ℝ → ℝ}
    (hi : Integrable g dateLaw) (hn : ∀ t, 0 ≤ g t)
    (hg : ∀ᵐ t ∂dateLaw, t ∈ Set.Icc (0:ℝ) 1 →
      (m:ℝ) * (1/2-t) ≤ √(m:ℝ)/100 → (m:ℝ) * (t-1/2) ≤ √(m:ℝ)/100 →
      √(m:ℝ)/20 ≤ g t) :
    (1:ℝ)/1000 ≤ ∫ t, g t ∂dateLaw := by
  let d := (√(m:ℝ)/100) / m
  let a := 1/2 - d
  let b := 1/2 + d
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hm' : 0 < (m:ℝ) := by linarith
  have hd : 0 ≤ d := by unfold d; positivity
  have hd' : d ≤ 1/2 := by
    have h := Real.sqrt_le_iff.mpr (show 0 ≤ (m:ℝ) ∧ (m:ℝ) ≤ (m:ℝ)^2 by
      constructor <;> nlinarith)
    exact (div_le_iff₀ hm').mpr (by linarith)
  have hab : a ≤ b := by unfold a b; linarith
  have hsub : Set.Ioc a b ⊆ Set.Ioc (0:ℝ) 1 :=
    Set.Ioc_subset_Ioc (by unfold a; linarith) (by unfold b; linarith)
  let f := (Set.Ioc a b).indicator (fun _ ↦ √(m:ℝ)/20)
  have he : (∫ t, f t ∂dateLaw) = (1:ℝ)/1000 := by
    unfold f
    rw [integral_indicator measurableSet_Ioc, setIntegral_const,
      dateLaw, measureReal_restrict_apply measurableSet_Ioc, Set.inter_eq_self_of_subset_left hsub,
      Real.volume_real_Ioc_of_le hab, smul_eq_mul]
    unfold a b d
    field_simp
    nlinarith [sq_sqrt hm'.le]
  rw [← he]
  refine integral_mono_ae ((integrable_const _).indicator measurableSet_Ioc) hi ?_
  filter_upwards [hg] with t h
  unfold f
  by_cases ht : t ∈ Set.Ioc a b
  · rw [Set.indicator_of_mem ht]
    have h' := Set.Ioc_subset_Icc_self (hsub ht)
    refine h h' ?_ ?_
    · rw [mul_comm, ← le_div_iff₀ hm']
      change 1/2 - t ≤ d
      exact by linarith [show 1/2 - d < t from ht.1]
    rw [mul_comm, ← le_div_iff₀ hm']
    change t - 1/2 ≤ d
    exact by linarith [show t ≤ 1/2 + d from ht.2]
  rw [Set.indicator_of_notMem ht]
  exact hn t

/-- In the one-sure experiment, the advantage of the positive part over the controller's
live rejection test has expectation at least one thousandth. Evenness is used by the
downstream price construction, while the strip estimate works at a real midpoint. -/
theorem sure_strip {n m N k S : ℕ} (hm : 2 ≤ m) (he : Even m) (hN : 901*m ≤ N)
    (R Z : Finset (Fin n)) (hR : R.card = m) (hZ : Z.card = N) (hd : Disjoint R Z)
    (j : Fin n) (hj : j ∉ R ∪ Z) (v : Draw n) (C : Controller n k S)
    (hk : 900*k ≤ m) (hs : log ((S:ℝ)+1) ≤ (Nat.log 2 m:ℝ)/7200) :
    (1:ℝ)/1000 ≤ ∫ x, max (pendingCount (x j) R x - (m:ℝ)/2) 0 -
      disagreement C none j true x v * (pendingCount (x j) R x - (m:ℝ)/2) ∂dates n := by
  obtain ⟨r, rfl⟩ := he
  rw [← hR]
  change (1:ℝ)/1000 ≤ ∫ x, loss R j v C x ∂dates n
  have hp : MeasurePreserving (fun p : Draw n × ℝ ↦ Function.update p.1 j p.2)
      ((dates n).prod dateLaw) (dates n) := refresh (fun _ ↦ dateLaw) j
  have hi := loss_int R j v C
  have hi' : Integrable (fun p : Draw n × ℝ ↦ loss R j v C (Function.update p.1 j p.2))
      ((dates n).prod dateLaw) := (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
  have e := integral_map hp.measurable.aemeasurable (f := loss R j v C)
    (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)
  rw [hp.map_eq] at e
  rw [e, integral_prod_symm _ hi']
  refine average_strip hm hi'.integral_prod_right
    (fun t ↦ integral_nonneg fun _ ↦ loss_nn _ _ _ _ _) ?_
  filter_upwards [hi'.prod_left_ae] with t ht
  exact fun ht' hl hu ↦ fixed_date R j v C hm hN Z hR hZ hd hj hk hs ht' hl hu ht

end ProphetSeparation.Online

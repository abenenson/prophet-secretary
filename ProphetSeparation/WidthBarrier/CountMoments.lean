module

public import ProphetSeparation.WidthBarrier.Matching
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Fluctuations of the pending counts

`count_moments` linearizes a function of two counts using only first and second
difference estimates. The fourth moment uses only the first differences.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WidthBarrier

open MeasureTheory ProbabilityTheory Real Finset

variable {n : ℕ}

/-- Labels in the population whose dates are still ahead. -/
def pendingSet (t : ℝ) (A : Finset (Fin n)) (x : Draw n) := A.filter fun i ↦ t < x i

/-- Bounds on the count increments of a continuation value. -/
structure CountDifferences (m N r z : ℕ) (K : ℝ) (f : ℕ → ℕ → ℝ) : Prop where
  special : ∀ i j : ℕ, i < r → j ≤ z → |f (i+1) j - f i j| ≤ K / m
  background : ∀ i j : ℕ, i ≤ r → j < z → |f i (j+1) - f i j| ≤ K / N
  second : ∀ i j : ℕ, i+2 ≤ r → j ≤ z → |f (i+2) j - 2*f (i+1) j + f i j| ≤ K / (m:ℝ)^2

theorem pendingSet_card (t : ℝ) (A : Finset (Fin n)) (x : Draw n) :
    ((pendingSet t A x).card : ℝ) = pendingCount t A x := by
  exact natCast_card_filter _ _

private lemma card_bound (t : ℝ) (A : Finset (Fin n)) (x : Draw n) :
    (pendingSet t A x).card ≤ A.card := card_filter_le _ _

private lemma pending_meas (t : ℝ) (i : Fin n) : Measurable (pending t i) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
    measurable_const measurable_const

private lemma card_meas (t : ℝ) (A : Finset (Fin n)) :
    Measurable (fun x ↦ (pendingSet t A x).card) := by
  have hm : Measurable (pendingCount t A) := by
    exact Finset.measurable_sum _ fun i _ ↦ pending_meas t i
  simpa only [← pendingSet_card, Nat.floor_natCast] using
    (show Measurable (fun x ↦ ⌊pendingCount t A x⌋₊) from hm.nat_floor)

/-- An arbitrary function of the two counts is integrable. -/
theorem integrable_counts (t : ℝ) (R Z : Finset (Fin n)) (f : ℕ → ℕ → ℝ) :
    Integrable (fun x ↦ f (pendingSet t R x).card (pendingSet t Z x).card) (dates n) := by
  let s := (range (R.card+1)) ×ˢ (range (Z.card+1))
  have hm := (measurable_of_countable (fun p : ℕ × ℕ ↦ f p.1 p.2)).comp
    ((card_meas t R).prodMk (card_meas t Z))
  refine Integrable.of_bound hm.aestronglyMeasurable (∑ p ∈ s, ‖f p.1 p.2‖) ?_
  refine ae_of_all _ fun x ↦ single_le_sum (f := fun p : ℕ × ℕ ↦ ‖f p.1 p.2‖)
    (fun i _ ↦ norm_nonneg _) (a := ((pendingSet t R x).card, (pendingSet t Z x).card)) ?_
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_bound _ _ _)),
    mem_range.mpr (Nat.lt_succ_of_le (card_bound _ _ _))⟩

private def dev (t : ℝ) (A : Finset (Fin n)) (x : Draw n) :=
  pendingCount t A x - A.card * (1 - t)

private lemma dev_int (t : ℝ) (A : Finset (Fin n)) (g : ℝ → ℝ) :
    Integrable (fun x ↦ g (dev t A x)) (dates n) := by
  simpa only [dev, pendingSet_card] using
    integrable_counts t A A (fun i _ ↦ g (i - A.card * (1 - t)))

private lemma dev_sq {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (A : Finset (Fin n)) :
    (∫ x, dev t A x ^ 2 ∂dates n) ≤ A.card / (4 : ℝ) := by
  have hm : MemLp (pendingCount t A) 2 (dates n) :=
    memLp_finsetSum _ fun i _ ↦ pending_mem t i
  have h := count_variance t A
  rw [variance_eq_integral hm.aemeasurable, count_mean ht] at h
  exact h

private lemma dev_mean {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (A : Finset (Fin n)) :
    (∫ x, dev t A x ∂dates n) = 0 := by
  have hm : MemLp (pendingCount t A) 2 (dates n) :=
    memLp_finsetSum _ fun i _ ↦ pending_mem t i
  unfold dev
  rw [integral_sub (hm.integrable (by norm_num)) (integrable_const _), count_mean ht]
  simp

private lemma cross_zero {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    {i : Fin n} {A : Finset (Fin n)} (hi : i ∉ A) :
    (∫ x, dev t A x ^ 3 * dev t {i} x ∂dates n) = 0 := by
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  have : IsProbabilityMeasure μ := by constructor; simp [μ, Real.volume_Ioc]
  have hd : iIndepFun (pending (n := n) t) (dates n) :=
    iIndepFun_pi (μ := fun _ : Fin n ↦ μ) (X := fun _ v ↦ if t < v then (1:ℝ) else 0)
      (fun _ ↦ (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const).aemeasurable)
  have h : IndepFun (pendingCount t A) (pendingCount t {i}) (dates n) := by
    have e : pendingCount t A = ∑ j ∈ A, pending t j := by ext; simp [pendingCount]
    rw [e, show pendingCount t {i} = pending t i by ext; simp [pendingCount]]
    exact hd.indepFun_finsetSum_of_notMem (pending_meas t) hi
  have hh : IndepFun (fun x ↦ dev t A x ^ 3) (dev t {i}) (dates n) :=
    h.comp (show Measurable fun v : ℝ ↦ (v - A.card * (1-t)) ^ 3 by fun_prop)
      (show Measurable fun v : ℝ ↦ v - ({i} : Finset _).card * (1-t) by fun_prop)
  rw [hh.integral_fun_mul_eq_mul_integral (dev_int t A (· ^ 3)).aestronglyMeasurable
    (dev_int t {i} id).aestronglyMeasurable, dev_mean ht, mul_zero]

private lemma fourth_step (x y : ℝ) (hy : |y| ≤ 1) :
    (x + y)^4 ≤ x^4 + 4 * (x^3 * y) + 8 * x^2 + 3 := by
  have hy2 : y^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hy4 : y^4 ≤ 1 := by nlinarith [sq_nonneg (y^2)]
  nlinarith only [mul_le_mul_of_nonneg_left hy2 (sq_nonneg x),
    sq_nonneg (x*y - y^2), hy4]

private lemma dev_fourth {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (A : Finset (Fin n)) :
    (∫ x, dev t A x ^ 4 ∂dates n) ≤ 3 * (A.card:ℝ)^2 := by
  induction A using Finset.induction_on with
  | empty => simp [dev, pendingCount]
  | @insert i A hi ih =>
    have hc : Integrable (fun x ↦ dev t A x ^ 3 * dev t {i} x) (dates n) := by
      simpa only [dev, pendingSet_card] using integrable_counts t A {i}
        (fun a b ↦ (a - A.card * (1-t))^3 * (b - ({i} : Finset _).card * (1-t)))
    have h1 := dev_int t A (· ^ 4)
    have h2 := hc.const_mul 4
    have h3 := (dev_int t A (· ^ 2)).const_mul 8
    refine (integral_mono (dev_int t (insert i A) (· ^ 4))
      (((h1.add h2).add h3).add (integrable_const (3:ℝ))) ?_).trans ?_
    · intro x
      have e : dev t (insert i A) x = dev t A x + dev t {i} x := by
        simp [dev, pendingCount, hi]
        ring
      simp only [Pi.add_apply, e]
      apply fourth_step
      simp only [dev, pendingCount, sum_singleton, card_singleton, Nat.cast_one, pending]
      split <;> rw [abs_le] <;> constructor <;> linarith [ht.1, ht.2]
    · rw [integral_add' ((h1.add h2).add h3) (integrable_const _),
        integral_add' (h1.add h2) h3, integral_add' h1 h2, integral_const_mul,
        integral_const_mul, cross_zero ht hi,
        integral_const, probReal_univ, one_smul, card_insert_of_notMem hi, Nat.cast_add,
        Nat.cast_one]
      linarith [dev_sq ht A, Nat.cast_nonneg (α := ℝ) A.card]

private lemma fourth_add (x y : ℝ) : (x + y)^4 ≤ 8 * (x^4 + y^4) := by
  nlinarith only [sq_nonneg (x^2 - y^2), sq_nonneg ((x-y)^2),
    mul_nonneg (sq_nonneg (x-y)) (sq_nonneg (x+y))]

private def size (t : ℝ) (A : Finset (Fin n)) (m : ℕ) (x : Draw n) :=
  (|dev t A x| + 1) / m

private lemma size_int (t : ℝ) (A : Finset (Fin n)) (m : ℕ) (g : ℝ → ℝ) :
    Integrable (fun x ↦ g (size t A m x)) (dates n) :=
  dev_int t A (fun v ↦ g ((|v| + 1) / m))

private lemma sizes {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) {A : Finset (Fin n)}
    {m : ℕ} (hm : 1 ≤ (m:ℝ)) (ha : A.card ≤ m) :
    (∫ x, size t A m x ∂dates n) ≤ 2 * (1 / √m) ∧
    (∫ x, size t A m x ^ 2 ∂dates n) ≤ 4 / m ∧
    (∫ x, size t A m x ^ 4 ∂dates n) ≤ 32 / (m:ℝ)^2 := by
  have hp : 0 < (m:ℝ) := by linarith
  have hc : (A.card:ℝ) ≤ m := by exact_mod_cast ha
  have hs : (∫ x, size t A m x ^ 2 ∂dates n) ≤ 4 / m := by
    simp only [size, div_pow, integral_div]
    rw [div_le_div_iff₀ (by positivity) hp]
    have hh : (∫ x, (|dev t A x| + 1)^2 ∂dates n) ≤ 4 * (m:ℝ) := by
      refine (integral_mono (dev_int t A (fun v ↦ (|v| + 1)^2))
        (((dev_int t A (· ^ 2)).const_mul 2).add (integrable_const (2:ℝ))) ?_).trans ?_
      · intro x
        simp only [Pi.add_apply]
        nlinarith only [sq_nonneg (|dev t A x| - 1), sq_abs (dev t A x)]
      · rw [integral_add' ((dev_int t A (· ^ 2)).const_mul 2) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, one_smul]
        linarith [dev_sq ht A]
    nlinarith [mul_le_mul_of_nonneg_right hh hp.le]
  refine ⟨?_, hs, ?_⟩
  · have h := integral_nonneg (μ := dates n)
      (f := fun x ↦ (size t A m x - 2 * (1 / √m))^2) fun _ ↦ sq_nonneg _
    have he (x) : (size t A m x - 2 * (1 / √m))^2 =
        size t A m x ^ 2 - (4 / √m) * size t A m x + 4 / m := by
      have e := Real.sq_sqrt hp.le
      field_simp
      nlinarith
    simp_rw [he] at h
    have h1 := size_int t A m (· ^ 2)
    have h2 := (show Integrable (size t A m) (dates n) from size_int t A m id).const_mul
      (4 / √m)
    have hi : Integrable (fun x ↦ size t A m x ^ 2 - (4 / √m) * size t A m x)
        (dates n) := h1.sub h2
    rw [integral_add hi (integrable_const _), integral_sub h1 h2,
      integral_const_mul, integral_const, probReal_univ, one_smul] at h
    apply le_of_mul_le_mul_left _ (show 0 < 4 / √(m:ℝ) by positivity)
    rw [show 4 / √(m:ℝ) * (2 * (1 / √m)) = 8 / m by
      rw [mul_one_div, div_mul_div_comm, Real.mul_self_sqrt hp.le]; norm_num]
    rw [show (8:ℝ) / m = 4 / m + 4 / m by ring]
    linarith
  · simp only [size, div_pow, integral_div]
    have hh : (∫ x, (|dev t A x| + 1)^4 ∂dates n) ≤ 32 * (m:ℝ)^2 := by
      refine (integral_mono (dev_int t A (fun v ↦ (|v| + 1)^4))
        (((dev_int t A (· ^ 4)).add (integrable_const (1:ℝ))).const_mul 8) ?_).trans ?_
      · intro x
        simpa [show |dev t A x|^4 = dev t A x ^ 4 by
          rw [show 4 = 2*2 by rfl, pow_mul, sq_abs, ← pow_mul]] using
          fourth_add |dev t A x| 1
      · rw [integral_const_mul, integral_add' (dev_int t A (· ^ 4)) (integrable_const _),
          integral_const, probReal_univ, one_smul]
        nlinarith [dev_fourth ht A, Nat.cast_nonneg (α := ℝ) A.card]
    exact (div_le_div_of_nonneg_right hh (by positivity)).trans_eq (by field_simp)

private lemma steps (g : ℕ → ℝ) (a b : ℕ) {C : ℝ}
    (h : ∀ i, min a b ≤ i → i < max a b → |g (i+1) - g i| ≤ C) :
    |g a - g b| ≤ C * |(a:ℝ) - b| := by
  have hs := dist_le_Ico_sum_of_dist_le (f := g) (d := fun _ ↦ C)
    (min_le_max : min a b ≤ max a b) fun lo hi ↦ by
      rw [dist_comm, Real.dist_eq]
      exact h _ lo hi
  rw [Real.dist_eq, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub min_le_max,
    mul_comm] at hs
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab] at hs
    rwa [abs_sub_comm (a:ℝ), abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab))]
  · rw [min_eq_right hab, max_eq_left hab, abs_sub_comm] at hs
    rwa [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab) : 0 ≤ (a:ℝ) - b)]

private lemma affine (g : ℕ → ℝ) {r k : ℕ} {C H : ℝ} (hc : 0 ≤ C) (hh : 0 ≤ H)
    (hk : k ≤ r) (hk' : r ≠ 0 → k < r)
    (h : ∀ i, i < r → |g (i+1) - g i| ≤ C)
    (h2 : ∀ i, i+2 ≤ r → |g (i+2) - 2*g (i+1) + g i| ≤ H) :
    ∃ a : ℝ, |a| ≤ C ∧ ∀ i ≤ r,
      |g i - g k - a * ((i:ℝ) - k)| ≤ H * |(i:ℝ) - k|^2 := by
  by_cases hr : r = 0
  · refine ⟨0, by simpa, fun i hi ↦ ?_⟩
    rw [show i = k by omega]
    simp
  let d (i : ℕ) := g (i+1) - g i
  refine ⟨d k, h _ (hk' hr), fun i hi ↦ ?_⟩
  rw [show g i - g k - d k * ((i:ℝ) - k) =
      (g i - d k * i) - (g k - d k * k) by ring, sq, ← mul_assoc]
  apply steps (fun j ↦ g j - d k * j)
  intro j hj hj'
  rw [Nat.cast_add, Nat.cast_one,
    show g (j+1) - d k * (j+1:ℝ) - (g j - d k * j) = d j - d k by unfold d; ring]
  refine (steps d j k (C := H) ?_).trans (mul_le_mul_of_nonneg_left ?_ hh)
  · intro l _ hl
    rw [show d (l+1) - d l = g (l+2) - 2*g (l+1) + g l by unfold d; ring]
    exact h2 _ (by have := hk' hr; omega)
  · have hl : min (i:ℝ) k ≤ j := by exact_mod_cast hj
    have hu : (j:ℝ) ≤ max (i:ℝ) k := by exact_mod_cast hj'.le
    rcases le_total (i:ℝ) k with he | he
    · rw [min_eq_left he] at hl
      rw [max_eq_right he] at hu
      rw [abs_of_nonpos (sub_nonpos.mpr hu), abs_of_nonpos (sub_nonpos.mpr he)]
      linarith
    · rw [min_eq_right he] at hl
      rw [max_eq_left he] at hu
      rw [abs_of_nonneg (sub_nonneg.mpr hl), abs_of_nonneg (sub_nonneg.mpr he)]
      linarith

private lemma center {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (A : Finset (Fin n)) :
    ∃ k : ℕ, k ≤ A.card ∧ (A.card ≠ 0 → k < A.card) ∧
      ∀ x, |((pendingSet t A x).card:ℝ) - k| ≤ |dev t A x| + 1 := by
  let p := A.card * (1-t)
  have hp : 0 ≤ p := mul_nonneg (by positivity) (sub_nonneg.mpr ht.2)
  have hu : p ≤ (A.card:ℝ) := mul_le_of_le_one_right (by positivity) (by linarith [ht.1])
  let k := min ⌊p⌋₊ (A.card - 1)
  have hk : (k:ℝ) ≤ p := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hp)
  have hl : p ≤ (k:ℝ) + 1 := by
    rcases le_total ⌊p⌋₊ (A.card - 1) with h | h
    · simp only [k, min_eq_left h]
      exact (Nat.lt_floor_add_one p).le
    · simp only [k, min_eq_right h]
      exact hu.trans (by exact_mod_cast (show A.card ≤ A.card - 1 + 1 by omega))
  refine ⟨k, by unfold k; omega, by unfold k; omega, fun x ↦ ?_⟩
  rw [pendingSet_card]
  exact (abs_sub_le _ p _).trans (add_le_add le_rfl (abs_le.mpr ⟨by linarith, by linarith⟩))

private lemma offsets {U : Draw n → ℝ} {c τ B b : ℝ}
    (hi : Integrable U (dates n)) (he : |(∫ x, U x ∂dates n) - τ| ≤ b)
    (hu : (∫ x, |U x - c| ∂dates n) ≤ B) :
    |c - τ| ≤ B + b ∧ (∫ x, |U x - τ| ∂dates n) ≤ 2 * B + b := by
  have hc : |c - τ| ≤ B + b := by
    refine (abs_sub_le _ (∫ x, U x ∂dates n) _).trans (add_le_add ?_ he)
    rw [abs_sub_comm]
    refine le_trans ?_ hu
    have h := abs_integral_le_integral_abs (μ := dates n) (f := fun x ↦ U x - c)
    rwa [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul] at h
  refine ⟨hc, ?_⟩
  have hj : Integrable (fun x ↦ |U x - c|) (dates n) := (hi.sub (integrable_const _)).abs
  refine (integral_mono ((hi.sub (integrable_const τ)).abs)
    (hj.add (integrable_const |c-τ|)) (fun x ↦ abs_sub_le (U x) c τ)).trans ?_
  rw [integral_add' hj (integrable_const _), integral_const, probReal_univ, one_smul]
  linarith

private lemma envelope {U V W : Draw n → ℝ} {c K B D : ℝ} (hK : 0 ≤ K)
    (hi : Integrable U (dates n)) (hv : Integrable V (dates n)) (hw : Integrable W (dates n))
    (h : ∀ x, |U x - c| ≤ K * (V x + W x)) (h1 : (∫ x, V x ∂dates n) ≤ B)
    (h2 : (∫ x, W x ∂dates n) ≤ D) :
    (∫ x, |U x - c| ∂dates n) ≤ K * (B + D) := by
  refine (integral_mono ((hi.sub (integrable_const c)).abs)
    ((hv.add hw).const_mul K) h).trans ?_
  rw [integral_const_mul, integral_add' hv hw]
  exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hK

private lemma tail_bound {t τ K c : ℝ} {R Z : Finset (Fin n)} {m N : ℕ}
    {F : Draw n → ℝ} (hm : 1 ≤ (m:ℝ)) (hmN : m ≤ N) (hK : 0 ≤ K)
    (hi : Integrable F (dates n)) (he : |(∫ x, F x ∂dates n) - τ| ≤ K * (1/(m:ℝ) + 1/N))
    (h : ∀ x, |F x - c| ≤ K * (size t R m x + size t Z N x))
    (hr : (∫ x, size t R m x ∂dates n) ≤ 2 * (1 / √m))
    (hz : (∫ x, size t Z N x ∂dates n) ≤ 2 * (1 / √N))
    (hr4 : (∫ x, size t R m x ^ 4 ∂dates n) ≤ 32 / (m:ℝ)^2)
    (hz4 : (∫ x, size t Z N x ^ 4 ∂dates n) ≤ 32 / (N:ℝ)^2) :
    (∫ x, |F x - τ| ^ 4 ∂dates n) ≤ 15000 * K^4 / (m:ℝ)^2 := by
  have hp : 0 < (m:ℝ) := by linarith
  have hn : (m:ℝ) ≤ N := by exact_mod_cast hmN
  have hs := Real.sqrt_pos.2 hp
  have h0 := (offsets hi he (envelope hK hi (size_int t R m id) (size_int t Z N id)
    h hr hz)).1
  have hc : |c - τ| ≤ 6 * K / √m := by
    refine h0.trans ?_
    rw [show 6 * K / √m = K * (6 * (1 / √m)) by ring, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hK
    linarith [one_div_le_one_div_of_le hs (Real.sqrt_le_sqrt hn),
      one_div_le_one_div_of_le hp hn,
      one_div_le_one_div_of_le hs (Real.sqrt_le_iff.mpr ⟨hp.le, by nlinarith⟩)]
  have htau : |c-τ|^4 ≤ 1296 * K^4 / (m:ℝ)^2 := by
    refine (pow_le_pow_left₀ (abs_nonneg _) hc 4).trans_eq ?_
    rw [div_pow, mul_pow, show (√(m:ℝ))^4 = (m:ℝ)^2 by
      rw [show 4 = 2*2 by rfl, pow_mul, Real.sq_sqrt hp.le]]
    norm_num
  have hpoint (x : Draw n) : |F x - τ|^4 ≤
      8 * (8 * K^4 * (size t R m x ^ 4 + size t Z N x ^ 4) + |c-τ|^4) := by
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le _ c _) 4).trans
      ((fourth_add _ _).trans ?_)
    gcongr
    refine (pow_le_pow_left₀ (abs_nonneg _) (h x) 4).trans ?_
    rw [mul_pow, mul_comm 8, mul_assoc]
    exact mul_le_mul_of_nonneg_left (fourth_add _ _) (by positivity)
  have i1 := size_int t R m (· ^ 4)
  have i2 := size_int t Z N (· ^ 4)
  have i3 := (i1.add i2).const_mul (8*K^4)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
    ((i3.add (integrable_const (|c-τ|^4))).const_mul 8) (ae_of_all _ hpoint)).trans ?_
  rw [integral_const_mul, integral_add' i3 (integrable_const _), integral_const_mul,
    integral_add' i1 i2, integral_const, probReal_univ, one_smul]
  have hz' := hz4.trans (div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (pow_le_pow_left₀ hp.le hn 2))
  have hh := mul_le_mul_of_nonneg_left (add_le_add hr4 hz') (show 0 ≤ 8*K^4 by positivity)
  rw [show 15000 * K^4 / (m:ℝ)^2 =
    8 * (8*K^4 * (32 / (m:ℝ)^2 + 32 / (m:ℝ)^2) + 1296*K^4 / (m:ℝ)^2) +
      536 * K^4 / (m:ℝ)^2 by ring]
  linarith only [htau, hh, show 0 ≤ 536 * K^4 / (m:ℝ)^2 by positivity]

/-- First-order approximation in the special count with a uniform fourth-moment bound.
The disjointness hypothesis is natural for the application. Only marginal moment
estimates are used here. -/
theorem count_moments (K : ℝ) (hK : 0 ≤ K) :
    ∃ L : ℝ, 0 < L ∧ ∀ {n m N : ℕ} (t τ : ℝ) (R Z : Finset (Fin n)) (f : ℕ → ℕ → ℝ),
      2 ≤ m → m ≤ N → R.card ≤ m → Z.card ≤ N → Disjoint R Z → t ∈ Set.Icc (0:ℝ) 1 →
      CountDifferences m N R.card Z.card K f →
      let F := fun x ↦ f (pendingSet t R x).card (pendingSet t Z x).card
      |(∫ x, F x ∂dates n) - τ| ≤ K * (1/(m:ℝ) + 1/(N:ℝ)) →
      ∃ a : ℝ, |a| ≤ L/m ∧
        (∫ x, |F x - τ - a * (pendingCount t R x - R.card * (1-t))| ∂dates n) ≤
          L * (1/Real.sqrt N + 1/(m:ℝ)) ∧
        (∫ x, |F x - τ|^4 ∂dates n) ≤ L / (m:ℝ)^2 := by
  let L := 1 + 10*K + 15000*K^4
  refine ⟨L, by unfold L; positivity, ?_⟩
  intro n m N t τ R Z f hm hmN hR hZ _ ht hf F he
  have mp : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hn : (m:ℝ) ≤ N := by exact_mod_cast hmN
  obtain ⟨r, hr, hr', er⟩ := center ht R
  obtain ⟨z, hz, _, ez⟩ := center ht Z
  obtain ⟨a, ha, hd⟩ := affine (fun i ↦ f i z) (C := K/m) (H := K/(m:ℝ)^2)
    (by positivity) (by positivity) hr hr' (fun i hi ↦ hf.special i _ hi hz)
    (fun i hi ↦ hf.second i _ hi hz)
  have hi : Integrable F (dates n) := integrable_counts _ _ _ _
  have bg (x : Draw n) :
      |F x - f (pendingSet t R x).card z| ≤ K * size t Z N x := by
    unfold size
    rw [← mul_div_assoc, mul_div_right_comm]
    refine (steps (f (pendingSet t R x).card) _ _ ?_).trans
      (mul_le_mul_of_nonneg_left (ez x) (by positivity))
    exact fun i _ hh ↦ hf.background _ _ (card_bound _ _ _)
      (hh.trans_le (max_le (card_bound _ _ _) hz))
  have hL : 10*K ≤ L := by unfold L; linarith [show 0 ≤ K^4 by positivity]
  obtain ⟨hr1, hr2, hr4⟩ := sizes ht mp hR
  obtain ⟨hz1, _, hz4⟩ := sizes ht (mp.trans hn) hZ
  refine ⟨a, ha.trans (div_le_div_of_nonneg_right (by linarith : K ≤ L) (by positivity)),
    ?_, ?_⟩
  · let U := fun x ↦ F x - a * dev t R x
    let c := f r z - a * ((r:ℝ) - R.card * (1-t))
    have hv : Integrable (dev t R) (dates n) := dev_int t R id
    have hu : Integrable U (dates n) := hi.sub (hv.const_mul a)
    have heu : |(∫ x, U x ∂dates n) - τ| ≤ K * (1/(m:ℝ) + 1/N) := by
      unfold U
      rwa [integral_sub hi (hv.const_mul a), integral_const_mul, dev_mean ht, mul_zero, sub_zero]
    have hb (x) : |U x - c| ≤ K * (size t R m x ^ 2 + size t Z N x) := by
      let i := (pendingSet t R x).card
      have ei : (i:ℝ) = pendingCount t R x := pendingSet_card _ _ _
      rw [show U x - c = f i z - f r z - a * ((i:ℝ) - r) + (F x - f i z) by
        unfold U c dev; rw [ei]; ring, mul_add]
      refine (abs_add_le _ _).trans (add_le_add ((hd i (card_bound _ _ _)).trans ?_) (bg x))
      unfold size
      rw [div_pow, ← mul_div_assoc, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (er x) 2) (by positivity)
    have hu' := (offsets hu heu (envelope hK hu (size_int t R m (· ^ 2))
      (size_int t Z N id) hb hr2 hz1)).2
    simp only [U, dev, sub_right_comm (F _) (a * _) τ] at hu'
    refine hu'.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hL (by positivity)))
    have hmn := one_div_le_one_div_of_le (show 0 < (m:ℝ) by linarith) hn
    rw [show (4:ℝ)/m = 4 * (1/m) by ring]
    linarith only [mul_le_mul_of_nonneg_left hmn hK, show 0 ≤ K * (1 / √N) by positivity]
  · refine (tail_bound mp hmN hK hi he (c := f r z) ?_ hr1 hz1 hr4 hz4).trans
      (div_le_div_of_nonneg_right (by unfold L; linarith) (by positivity))
    intro x
    rw [add_comm, mul_add]
    refine (abs_sub_le _ (f (pendingSet t R x).card z) _).trans (add_le_add (bg x) ?_)
    unfold size
    rw [← mul_div_assoc, mul_div_right_comm]
    refine (steps (fun i ↦ f i z) _ _ ?_).trans
      (mul_le_mul_of_nonneg_left (er x) (by positivity))
    exact fun i _ hh ↦ hf.special _ _ (hh.trans_le (max_le (card_bound _ _ _) hr)) hz

end ProphetSeparation.WidthBarrier

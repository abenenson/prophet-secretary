module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Prediction on dyadic blocks

`predictor` bounds the sum of absolute correlations of a bounded read-once branching
program with its independent uniform input signs. The multiscale argument is inspired
by Braverman, Garg and Woodruff, *The Coin Problem with Applications to Data Streams*.
-/

@[expose] public noncomputable section

open Finset Real
open scoped BigOperators

namespace ProphetSeparation.WidthBarrier

/-- A deterministic time-dependent read-once program with a bounded terminal output. -/
structure Program (m w : ℕ) where
  start : Fin w
  step : Fin m → Fin w → Bool → Fin w
  out : Fin w → ℝ
  bound : ∀ y, |out y| ≤ 1

variable {m w : ℕ}

/-- State after reading the first `t` bits, frozen after the last bit. -/
def Program.state (P : Program m w) (x : Fin m → Bool) : ℕ → Fin w
  | 0 => P.start
  | t + 1 => if h : t < m then P.step ⟨t, h⟩ (P.state x t) (x ⟨t, h⟩) else P.state x t

/-- Terminal output on the input tape. -/
def Program.eval (P : Program m w) (x : Fin m → Bool) : ℝ := P.out (P.state x m)

/-- The sign at the zero-based position `i`. -/
def bit (x : Fin m → Bool) (i : Fin m) : ℝ := if x i then 1 else -1

/-- Correlation with the `i`th sign under the uniform law on tapes. -/
def Program.corr (P : Program m w) (i : Fin m) : ℝ :=
  𝔼 x : Fin m → Bool, P.eval x * bit x i


private abbrev Tape (m : ℕ) := Fin m → Bool

private def flipBit (i : Fin m) (x : Tape m) : Tape m :=
  fun j ↦ if j = i then !(x j) else x j

private lemma paired (i : Fin m) (F : Tape m → ℝ) :
    (𝔼 x, F x) = 𝔼 x, (F x + F (flipBit i x)) / 2 := by
  have hf : Function.Involutive (flipBit i) := by
    intro x
    funext j
    by_cases h : j = i <;> simp [flipBit, h]
  have he := Fintype.expect_bijective _ hf.bijective (fun x ↦ F (flipBit i x)) F
    (fun _ ↦ rfl)
  rw [← expect_div, expect_add_distrib, he]
  ring

private lemma bit_flip (x : Tape m) (i : Fin m) : bit (flipBit i x) i = -bit x i := by
  cases h : x i <;> simp [bit, flipBit, h]

private def Past (a : ℕ) (H : Tape m → ℝ) : Prop :=
  ∀ (i : Fin m), a ≤ i.val → ∀ x, H (flipBit i x) = H x

private lemma fair (i : Fin m) (H : Tape m → ℝ) (h : Past i.val H) :
    (𝔼 x, H x * bit x i) = 0 := by
  rw [paired i]
  apply expect_eq_zero
  intro x _
  rw [h i le_rfl, bit_flip]
  ring

/-- With a single state the output is constant, for every tape length. -/
theorem width_one (P : Program m 1) : (∑ i, |P.corr i|) = 0 := by
  apply sum_eq_zero
  intro i _
  apply abs_eq_zero.mpr
  apply fair
  intro j _ x
  exact congrArg P.out (Subsingleton.elim _ _)

private lemma mgf_step (a u : ℝ) :
    (exp (u + a - a ^ 2 / 2) + exp (u - a - a ^ 2 / 2)) / 2 ≤ exp u := by
  have h := cosh_le_exp_half_sq a
  rw [cosh_eq] at h
  rw [exp_sub, exp_sub, exp_add, sub_eq_add_neg u, exp_add]
  field_simp
  linarith

private def gain (a z : ℝ) : ℝ := a * z - a ^ 2 / 2

private lemma mgf (b : Fin m → Tape m → ℝ) (hb : ∀ i, Past i.val (b i))
    (s : Finset (Fin m)) :
    (𝔼 x, exp (∑ i ∈ s, gain (b i x) (bit x i))) ≤ 1 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s hi ih =>
    have hn : i ∉ s := fun h ↦ lt_irrefl _ (hi i h)
    rw [paired i]
    refine le_trans (expect_le_expect ?_) ih
    intro x _
    have he : (∑ j ∈ s, gain (b j (flipBit i x)) (bit (flipBit i x) j)) =
        ∑ j ∈ s, gain (b j x) (bit x j) := by
      apply sum_congr rfl
      intro j hj
      rw [hb j i (hi j hj).le]
      simp [bit, flipBit, (hi j hj).ne]
    rw [sum_insert hn, sum_insert hn, he, hb i i le_rfl, bit_flip]
    let u := ∑ j ∈ s, gain (b j x) (bit x j)
    change (exp (gain _ _ + u) + exp (gain _ _ + u)) / 2 ≤ exp u
    unfold gain
    cases h : x i <;> simp only [bit, h, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one,
      neg_neg] <;> convert mgf_step (b i x) u using 1 <;> ring_nf

-- The state can depend on the tape. Sum the exponentials over all possible states
-- before applying the tangent inequality for exp at log w.
private lemma select (Y : Tape m → Fin w) (b : Fin w → Fin m → Tape m → ℝ)
    (hb : ∀ y i, Past i.val (b y i)) :
    (𝔼 x, ∑ i, gain (b (Y x) i x) (bit x i)) ≤ log w := by
  let F (y : Fin w) (x : Tape m) := ∑ i, gain (b y i x) (bit x i)
  have hw : 0 < (w : ℝ) := by exact_mod_cast (Y (fun _ ↦ false)).isLt.bot_lt
  have h : (𝔼 x, exp (F (Y x) x)) ≤ (w : ℝ) := by
    calc
      _ ≤ 𝔼 x, ∑ y, exp (F y x) := by
        apply expect_le_expect
        intro x _
        exact single_le_sum (f := fun y ↦ exp (F y x)) (fun _ _ ↦ (exp_pos _).le) (mem_univ _)
      _ ≤ ∑ _y : Fin w, (1 : ℝ) := by
        rw [expect_sum_comm]
        exact sum_le_sum fun y _ ↦ mgf _ (hb y) _
      _ = _ := by simp
  have ht : (𝔼 x, (F (Y x) x - log w + 1)) ≤ 𝔼 x, exp (F (Y x) x) / (w : ℝ) := by
    refine expect_le_expect fun x _ ↦ ?_
    simpa only [exp_sub, exp_log hw] using add_one_le_exp (F (Y x) x - log w)
  rw [expect_add_distrib, expect_sub_distrib, Fintype.expect_const, Fintype.expect_const,
    ← expect_div] at ht
  change (𝔼 x, F (Y x) x) ≤ log w
  linarith [(div_le_one hw).mpr h]

variable (P : Program m w)

-- Backward averaging over the unread signs.
private def future (t : ℕ) (y : Fin w) : ℝ :=
  if h : t < m then
    (future (t + 1) (P.step ⟨t, h⟩ y true) + future (t + 1) (P.step ⟨t, h⟩ y false)) / 2
  else P.out y
termination_by m - t

private def M (t : ℕ) (x : Tape m) : ℝ := future P t (P.state x t)

private lemma state_past (i : Fin m) (x : Tape m) {t : ℕ} (ht : t ≤ i.val) :
    P.state (flipBit i x) t = P.state x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : t < m := by omega
    have hn : (⟨t, h⟩ : Fin m) ≠ i := ne_of_lt ht
    simp [Program.state, h, ih (by omega), flipBit, hn]

private lemma M_past (t : ℕ) : Past t (M P t) := by
  intro i hi x
  unfold M
  rw [state_past P i x hi]

private lemma tower {a t : ℕ} (hat : a ≤ t) (H : Tape m → ℝ) (hH : Past a H) :
    (𝔼 x, M P t x * H x) = 𝔼 x, M P a x * H x := by
  induction t, hat using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [← ih]
    by_cases h : t < m
    · let i : Fin m := ⟨t, h⟩
      rw [paired i]
      apply expect_congr rfl
      intro x _
      rw [hH i ht, ← add_mul, ← div_mul_eq_mul_div]
      unfold M
      rw [future.eq_def P t, dite_eq_left h, Program.state, Program.state,
        dite_eq_left h, dite_eq_left h, state_past P i x le_rfl]
      cases hx : x ⟨t, h⟩ <;> simp [flipBit, i, hx, add_comm]
    · apply expect_congr rfl
      intro x _
      have h' : ¬t + 1 < m := by omega
      unfold M
      rw [future.eq_def P (t + 1), dite_eq_right h', future.eq_def P t, dite_eq_right h,
        Program.state, dite_eq_right h]

private def energy (t : ℕ) : ℝ := 𝔼 x, M P t x ^ 2

private lemma gap {a t : ℕ} (hat : a ≤ t) :
    (𝔼 x, (M P t x - M P a x) ^ 2) = energy P t - energy P a := by
  have h := tower P hat _ (M_past P a)
  simp only [← sq] at h
  unfold energy
  simp only [sub_sq, mul_assoc, expect_add_distrib, expect_sub_distrib, ← mul_expect, h]
  ring

private lemma energy_mono : Monotone (energy P) := by
  intro a t hat
  rw [← sub_nonneg, ← gap P hat]
  exact expect_nonneg fun _ _ ↦ sq_nonneg _

private lemma future_bound (t : ℕ) (y : Fin w) : |future P t y| ≤ 1 := by
  rw [future.eq_def]
  split
  next h =>
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    refine (abs_add_le _ _).trans ?_
    linarith only [future_bound (t + 1) (P.step ⟨t, h⟩ y true),
      future_bound (t + 1) (P.step ⟨t, h⟩ y false)]
  exact P.bound y
termination_by m - t

private lemma energy_le (t : ℕ) : energy P t ≤ 1 := by
  apply expect_le univ_nonempty
  intro x _
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (future_bound P t _)

private lemma corr_at (i : Fin m) {t : ℕ} (hit : i.val < t) :
    (𝔼 x, M P t x * bit x i) = P.corr i := by
  have hp : Past (i.val + 1) (fun x ↦ bit x i) := by
    intro j hj x
    have hn : i ≠ j := ne_of_lt hj
    simp [bit, flipBit, hn]
  have he : M P m = P.eval := by
    funext x
    unfold M Program.eval
    rw [future.eq_def, dite_eq_right (lt_irrefl _)]
  rw [tower P hit _ hp, ← tower P i.isLt _ hp, he]
  rfl

-- Time t counts bits already read. Position i is read at time i + 1.
private def block (m t L : ℕ) : Finset (Fin m) :=
  univ.filter fun i ↦ i.val + L < t ∧ t ≤ i.val + 2 * L

private lemma mem_block {i : Fin m} {t L : ℕ} :
    i ∈ block m t L ↔ i.val + L < t ∧ t ≤ i.val + 2 * L := by
  simp [block]

private lemma block_card (m t L : ℕ) : #(block m t L) ≤ L := by
  calc
    _ ≤ #(Ico (t - 2 * L) (t - L)) := by
      apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
      intro i hi
      obtain ⟨h₁, h₂⟩ := mem_block.mp hi
      exact mem_Ico.mpr (by omega)
    _ ≤ _ := by rw [Nat.card_Ico]; omega

private lemma unique_scale {i : Fin m} {t j k : ℕ}
    (hj : i ∈ block m t (2 ^ j)) (hk : i ∈ block m t (2 ^ k)) : j = k := by
  have hd : ∀ a b : ℕ, a < b → 2 * 2 ^ a ≤ 2 ^ b := by
    intro a b hab
    rw [mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hab
  have h := mem_block.mp hj
  have h' := mem_block.mp hk
  rcases lt_trichotomy j k with hlt | he | hgt
  · have := hd _ _ hlt
    omega
  · exact he
  · have := hd _ _ hgt
    omega

private lemma block_sum {L : ℕ} (hL : 2 * L ≤ m) (f : Fin m → ℝ) :
    ∑ t ∈ range (2 * m), ∑ i ∈ block m t L, f i = L * ∑ i, f i := by
  simp only [block, sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  have he : (range (2 * m)).filter (fun t ↦ i.val + L < t ∧ t ≤ i.val + 2 * L) =
      Ico (i.val + L + 1) (i.val + 2 * L + 1) := by
    ext t
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [he, sum_const, Nat.card_Ico, show i.val + 2 * L + 1 - (i.val + L + 1) = L by omega,
    nsmul_eq_mul]

-- Summing a lagged difference leaves at most d final terms of size at most one.
private lemma lag_sum (N d : ℕ) :
    ∑ t ∈ range N, (energy P t - energy P (t - d)) ≤ d := by
  have h₀ (t : ℕ) : 0 ≤ energy P t := expect_nonneg fun _ _ ↦ sq_nonneg _
  calc
    _ ≤ ∑ t ∈ range (d + N), (energy P t - energy P (t - d)) := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      exact fun t _ _ ↦ sub_nonneg.mpr (energy_mono P (Nat.sub_le _ _))
    _ ≤ ∑ t ∈ range d, energy P (N + t) := by
      rw [sum_sub_distrib, add_comm d N, sum_range_add, add_comm N d, sum_range_add]
      simp only [Nat.add_sub_cancel_left]
      have h := sum_nonneg (s := range d) (f := fun t ↦ energy P (t - d)) (fun _ _ ↦ h₀ _)
      linarith
    _ ≤ ∑ _t ∈ range d, (1 : ℝ) := sum_le_sum fun _ _ ↦ energy_le P _
    _ = _ := by simp


-- The coefficient includes the exponential parameter η. Only the earlier mean
-- sees the actual tape. The current state y is still hypothetical.
private def coeff (η : ℝ) (t L : ℕ) (y : Fin w) (i : Fin m) (x : Tape m) : ℝ :=
  (if 0 ≤ P.corr i then η / L else -(η / L)) *
    (future P t y - M P (t - 2 * L) x)

private lemma coeff_past (η : ℝ) (t L : ℕ) (y : Fin w) (i : Fin m)
    (hi : i ∈ block m t L) : Past i.val (coeff P η t L y i) := by
  intro j hj x
  have := mem_block.mp hi
  unfold coeff
  rw [M_past P _ j (by omega)]

private def score (η : ℝ) (t L : ℕ) (i : Fin m) : ℝ :=
  𝔼 x, gain (coeff P η t L (P.state x t) i x) (bit x i)

private lemma score_eq (η : ℝ) (t L : ℕ) (i : Fin m) (hi : i ∈ block m t L) :
    score P η t L i = η / L * |P.corr i| -
      (η / L) ^ 2 * (energy P t - energy P (t - 2 * L)) / 2 := by
  have h := mem_block.mp hi
  have ht : i.val < t := by omega
  have ha : t - 2 * L ≤ i.val := by omega
  have hp : Past i.val (M P (t - 2 * L)) := fun j hj ↦ M_past P _ j (ha.trans hj)
  let c := if 0 ≤ P.corr i then η / L else -(η / L)
  change (𝔼 x, gain (c * (M P t x - M P (t - 2 * L) x)) (bit x i)) = _
  simp only [gain, mul_assoc, sub_mul, mul_pow, expect_sub_distrib, ← expect_div, ← mul_expect,
    gap P (Nat.sub_le t (2 * L)), corr_at P i ht, fair i _ hp]
  unfold c
  split
  next hh => rw [abs_of_nonneg hh]; ring
  next hh => rw [abs_of_neg (not_le.mp hh)]; ring

private lemma block_score (η : ℝ) (t L : ℕ) :
    η / L * (∑ i ∈ block m t L, |P.corr i|) -
        L * ((η / L) ^ 2 * (energy P t - energy P (t - 2 * L)) / 2) ≤
      ∑ i ∈ block m t L, score P η t L i := by
  rw [sum_congr rfl (score_eq P η t L), sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  apply sub_le_sub_left
  have h := sub_nonneg.mpr (energy_mono P (Nat.sub_le t (2 * L)))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast block_card m t L) (by positivity)

private lemma scale_score (η : ℝ) {L : ℕ} (h₀ : 0 < L) (hL : 2 * L ≤ m) :
    η * (∑ i, |P.corr i|) - η ^ 2 ≤
      ∑ t ∈ range (2 * m), ∑ i ∈ block m t L, score P η t L i := by
  refine le_trans ?_ (sum_le_sum fun t _ ↦ block_score P η t L)
  rw [sum_sub_distrib, ← mul_sum, block_sum hL, ← mul_sum, ← sum_div, ← mul_sum]
  have hpos : 0 < (L : ℝ) := by exact_mod_cast h₀
  apply sub_le_sub
  · apply le_of_eq
    field_simp
  calc
    _ ≤ L * ((η / L) ^ 2 * (↑(2 * L : ℕ) : ℝ) / 2) := by
      gcongr
      exact lag_sum P _ _
    _ = η ^ 2 := by push_cast; field_simp


-- At fixed t each input bit belongs to at most one scale. Thus the quadratic
-- term in the exponential bound has no cross terms.
private lemma time_score (η : ℝ) (t J : ℕ) :
    ∑ j ∈ range J, ∑ i ∈ block m t (2 ^ j), score P η t (2 ^ j) i ≤ log w := by
  let scales (i : Fin m) := (range J).filter fun j ↦ i ∈ block m t (2 ^ j)
  let b (y : Fin w) (i : Fin m) (x : Tape m) :=
    ∑ j ∈ scales i, coeff P η t (2 ^ j) y i x
  have hb (y : Fin w) (i : Fin m) : Past i.val (b y i) := by
    intro k hk x
    apply sum_congr rfl
    intro j hj
    exact coeff_past P η t _ y i (mem_filter.mp hj).2 k hk x
  refine le_trans (le_of_eq ?_) (select (fun x ↦ P.state x t) b hb)
  rw [expect_sum_comm]
  simp only [block, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  have he : scales i =
      (range J).filter (fun j ↦ i.val + 2 ^ j < t ∧ t ≤ i.val + 2 * 2 ^ j) := by
    ext
    simp [scales, mem_block]
  rw [← he]
  by_cases h : (scales i).Nonempty
  · obtain ⟨j, hj⟩ := h
    have hu (k : ℕ) (hk : k ∈ scales i) : k = j :=
      unique_scale (mem_filter.mp hk).2 (mem_filter.mp hj).2
    rw [sum_eq_single_of_mem j hj (fun k hk hn ↦ (hn (hu k hk)).elim)]
    apply expect_congr rfl
    intro x _
    unfold b
    rw [sum_eq_single_of_mem j hj (fun k hk hn ↦ (hn (hu k hk)).elim)]
  · simp [b, not_nonempty_iff_eq_empty.mp h, gain]

/-- The squared sum of absolute first-order correlations times the number of dyadic
scales is at most eight times the tape length times the natural logarithm of the width.
The corollary `predictor_randomized` allows independent randomization. -/
theorem predictor :
    (∑ i, |P.corr i|) ^ 2 * (Nat.log 2 m : ℝ) ≤ 8 * m * Real.log w := by
  by_cases hm : m = 0
  · subst m
    simp
  let A := ∑ i, |P.corr i|
  let J := Nat.log 2 m
  let η := A / 2
  have h : (J : ℝ) * (η * A - η ^ 2) ≤ (2 * m : ℝ) * log w := by
    calc
      _ = ∑ _j ∈ range J, (η * A - η ^ 2) := by simp [mul_sub]
      _ ≤ ∑ j ∈ range J, ∑ t ∈ range (2 * m),
            ∑ i ∈ block m t (2 ^ j), score P η t (2 ^ j) i := by
        apply sum_le_sum
        intro j hj
        have hj' : j + 1 ≤ Nat.log 2 m := mem_range.mp hj
        apply scale_score P η (by positivity)
        rw [mul_comm, ← pow_succ]
        exact (Nat.pow_le_pow_right (by decide) hj').trans (Nat.pow_log_le_self 2 hm)
      _ ≤ ∑ _t ∈ range (2 * m), log w := by
        rw [sum_comm]
        exact sum_le_sum fun t _ ↦ time_score P η t J
      _ = _ := by simp
  change A ^ 2 * (J : ℝ) ≤ _
  unfold η at h
  linarith only [h]

open MeasureTheory

/-- The seed has an arbitrary probability law independent of the uniform input.
After fixing all auxiliary randomness, only the deterministic program remains.
The integral averages its correlations over the seed. -/
theorem predictor_randomized {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (family : Ω → Program m w)
    (h : ∀ i, AEStronglyMeasurable (fun ω ↦ (family ω).corr i) μ) :
    (∑ i, |∫ ω, (family ω).corr i ∂μ|) ^ 2 * (Nat.log 2 m : ℝ) ≤
      8 * m * Real.log w := by
  let J : ℝ := Nat.log 2 m
  let B : ℝ := 8 * m * Real.log w
  have hw : 1 ≤ (w : ℝ) := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
    exact_mod_cast (family ω).start.isLt.bot_lt
  have hB : 0 ≤ B := mul_nonneg (by positivity) (log_nonneg hw)
  have hJ : 0 ≤ J := by unfold J; positivity
  rcases hJ.eq_or_lt with hj | hj
  · change _ * J ≤ B
    rw [← hj, mul_zero]
    exact hB
  have hi (i : Fin m) : Integrable (fun ω ↦ |(family ω).corr i|) μ := by
    apply Integrable.abs
    refine (integrable_const (1 : ℝ)).mono' (h i) (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
    intro x _
    rw [abs_mul]
    have hb : |bit x i| = 1 := by unfold bit; split <;> simp
    rw [hb, mul_one]
    exact (family ω).bound _
  have ha : (∑ i, |∫ ω, (family ω).corr i ∂μ|) ≤ √(B / J) := by
    calc
      _ ≤ ∑ i, ∫ ω, |(family ω).corr i| ∂μ := sum_le_sum fun _ _ ↦ abs_integral_le_integral_abs
      _ = ∫ ω, ∑ i, |(family ω).corr i| ∂μ := (integral_finsetSum _ (fun i _ ↦ hi i)).symm
      _ ≤ ∫ _ω, √(B / J) ∂μ := by
        refine integral_mono (integrable_finsetSum _ (fun i _ ↦ hi i)) (integrable_const _) ?_
        intro ω
        exact le_sqrt_of_sq_le ((le_div_iff₀ hj).mpr (predictor (family ω)))
      _ = _ := by simp
  exact (le_div_iff₀ hj).mp ((le_sqrt (by positivity) (div_nonneg hB hJ)).mp ha)

end ProphetSeparation.WidthBarrier

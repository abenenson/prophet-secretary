module

public import ProphetSeparation.Date.Future
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From independent dates to a positional table

A positional rule may pre-sample the ordered dates. Here we eliminate
that randomization one position at a time. The induction in
`ordered_le_run` uses an entire family of possible remaining subsets so
that it must choose a shared table, even when the subsets differ.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Date

open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

open Barrier

variable (I : Instance n) (a : Rule n)

/-- Histories with the same number of rejections access the same slot. -/
theorem play_eq_run (e : FirstEligible n) (k : ℕ) (S : Finset (Fin n)) (h : History n) :
    play I (first e) k S h = run I e k S h.length := by
  induction k generalizing S h with
  | zero => rfl
  | succ k ih =>
    simp only [play, run, nextMean, first, act, ih, List.length_cons]

theorem run_eq {e f : FirstEligible n} (k : ℕ) (S : Finset (Fin n)) (l : ℕ)
    (h : ∀ m ≥ l, e m = f m) : run I e k S l = run I f k S l := by
  induction k generalizing S l with
  | zero => rfl
  | succ k ih =>
    rw [run, run, h l le_rfl]
    exact congrArg (· / (S.card : ℝ)) (sum_congr rfl fun i _ ↦
      congrArg _ (ih _ _ fun m hm ↦ h m (by omega)))

theorem fractional (i : Fin n) (u c : ℝ) :
    price I a i u + pass I a i u * c =
      (I i).mean fun v ↦ a.accept i v u * v + (1 - a.accept i v u) * c := by
  unfold price pass Law.mean
  rw [sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

variable {α : Type} (s : Finset α) (S : α → Finset (Fin n)) (w : α → ℝ)

/-- Collect indistinguishable decisions across a family of possible subsets. -/
private theorem collect (F : α → Fin n → ℝ → ℝ) :
    ∑ x ∈ s, w x * ∑ i ∈ S x, (I i).mean (F x i) =
      ∑ i, (I i).mean fun v ↦
        ∑ x ∈ s, (if i ∈ S x then w x else 0) * F x i v := by
  calc
    _ = ∑ i, ∑ x ∈ s, (if i ∈ S x then w x else 0) * (I i).mean (F x i) := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      simp only [ite_mul, zero_mul, sum_ite_mem, univ_inter, mul_sum]
    _ = _ := by
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [Law.mean, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

private theorem binary (v : ℝ) (C W : α → ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ∃ b : Bool, ∑ x ∈ s, W x * (p * v + (1 - p) * C x) ≤
      ∑ x ∈ s, W x * (if b then v else C x) := by
  have he : (∑ x ∈ s, W x * (p * v + (1 - p) * C x)) =
      p * (∑ x ∈ s, W x * v) + (1 - p) * ∑ x ∈ s, W x * C x := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [he]
  rcases le_total (∑ x ∈ s, W x * v) (∑ x ∈ s, W x * C x) with h | h
  · refine ⟨false, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith only [mul_le_mul_of_nonneg_left h hp.1]
  · refine ⟨true, ?_⟩
    simp only [↓reduceIte]
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp.2)]

/-- For a fixed suffix the current randomization can be removed using a
single table for all histories. Its only observations are label and value. -/
theorem extend (k l : ℕ) (hc : ∀ x ∈ s, (S x).card = k + 1)
    (u : ℝ) (e : FirstEligible n) :
    ∃ f : FirstEligible n,
      ∑ x ∈ s, w x * (∑ i ∈ S x, (price I a i u +
        pass I a i u * run I e k ((S x).erase i) (l + 1))) ≤
        (k + 1 : ℝ) * ∑ x ∈ s, w x * run I f (k + 1) (S x) l := by
  classical
  let C (i : Fin n) (x : α) := run I e k ((S x).erase i) (l + 1)
  let W (i : Fin n) (x : α) := if i ∈ S x then w x else 0
  choose b hb using fun (i : Fin n) (v : ℝ) ↦ binary s v (C i) (W i) (a.bounds i v u)
  let f : FirstEligible n := fun m ↦ if m = l then b else e m
  refine ⟨f, ?_⟩
  have he (x : α) (hx : x ∈ s) :
      (k + 1 : ℝ) * (w x * run I f (k + 1) (S x) l) =
        w x * ∑ i ∈ S x, (I i).mean (fun v ↦ if b i v then v else C i x) := by
    rw [mul_left_comm, run_mul I f (hc x hx)]
    apply congrArg (w x * ·)
    refine sum_congr rfl fun i _ ↦ ?_
    rw [run_eq I k _ _ (e := f) (f := e) (fun m hm ↦ ite_eq_right (by omega : m ≠ l))]
    simp [act, f, C]
  rw [mul_sum, sum_congr rfl he]
  simp only [fractional]
  rw [collect, collect]
  exact sum_le_sum fun i _ ↦ mean_mono _ fun v _ ↦ hb i v

/-- Fix one order statistic so that any upper estimate of its normalized
density already bounds the whole expectation. -/
private theorem choose_date (k : ℕ) {t : ℝ} (ht : t < 1) {f : ℝ → ℝ} (hf : Regular f) :
    ∃ u ∈ Ioo t 1, ∀ r : ℝ, f u ≤ (1 - u)^k * ((k + 1 : ℝ) * r) →
      (∫ x in t..1, f x) ≤ (1 - t)^(k+1) * r := by
  let d (u : ℝ) := (1 - u)^k * (k + 1 : ℝ)
  have hd : Regular d := regular_of_continuous (by unfold d; fun_prop)
  have hm : (∫ u in t..1, d u) = (1 - t)^(k+1) := by
    unfold d
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ x^k), sub_self, integral_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero, div_mul_cancel₀ _ (by positivity)]
  let z : ℝ := ∫ u in t..1, f u
  have hp : 0 < (1 - t)^(k+1) := pow_pos (sub_pos.mpr ht) _
  have hx : ∃ u ∈ Ioo t 1, d u * z ≤ f u * (1 - t)^(k+1) := by
    by_contra! h
    have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on
      (((hd.mul (reg_const z)).sub (hf.mul (reg_const ((1 - t)^(k+1))))).int t 1)
      (fun u hu ↦ sub_pos.mpr (h u hu)) ht
    rw [intervalIntegral.integral_sub ((hd.mul (reg_const z)).int _ _)
      ((hf.mul (reg_const _)).int _ _), intervalIntegral.integral_mul_const,
      hm, intervalIntegral.integral_mul_const] at hpos
    unfold z at hpos
    linarith
  obtain ⟨u, hu, h⟩ := hx
  refine ⟨u, hu, fun r hr ↦ ?_⟩
  have hu' : 0 < d u := mul_pos (pow_pos (sub_pos.mpr hu.2) _) (by positivity)
  apply le_of_mul_le_mul_left _ hu'
  refine h.trans ((mul_le_mul_of_nonneg_right hr hp.le).trans ?_)
  unfold d
  exact le_of_eq (by ring)

private theorem next_bound (k l : ℕ) (hc : ∀ x ∈ s, (S x).card = k + 1)
    (u : ℝ) (hu : u < 1) (e : FirstEligible n)
    (he : (∑ x ∈ s, ∑ i ∈ S x, w x * pass I a i u * ordered I a k ((S x).erase i) u) ≤
      (1 - u)^k * ∑ x ∈ s, ∑ i ∈ S x,
        w x * pass I a i u * run I e k ((S x).erase i) (l + 1)) :
    ∃ f : FirstEligible n, (∑ x ∈ s, w x * firstDensity I a k (S x) u) ≤
      (1 - u)^k * ((k + 1 : ℝ) * ∑ x ∈ s, w x * run I f (k + 1) (S x) l) := by
  obtain ⟨f, hf⟩ := extend I a s S w k l hc u e
  refine ⟨f, le_trans ?_ (mul_le_mul_of_nonneg_left hf (pow_nonneg (sub_nonneg.mpr hu.le) _))⟩
  simp only [firstDensity, mul_sum, mul_add, sum_add_distrib, mul_assoc] at he ⊢
  convert add_le_add (le_refl (∑ x ∈ s, ∑ i ∈ S x, w x * (price I a i u * (1 - u)^k))) he
    using 1
  simp only [mul_left_comm, mul_comm]

/-- One positional table dominates the date rule in any fixed weighted
combination of continuation games at a common slot and date. -/
theorem ordered_le_run (k : ℕ) :
    ∀ {β : Type} (b : Finset β) (T : β → Finset (Fin n)) (W : β → ℝ) (l : ℕ) (t : ℝ),
    t < 1 → (∀ x ∈ b, (T x).card = k) →
    ∃ e : FirstEligible n, (∑ x ∈ b, W x * ordered I a k (T x) t) ≤
      (1 - t)^k * ∑ x ∈ b, W x * run I e k (T x) l := by
  induction k with
  | zero =>
    intro β b T W l t _ _
    exact ⟨fun _ _ _ ↦ false, by simp [ordered, run]⟩
  | succ k ih =>
    intro β b T W l t ht hc
    have hr (x : β) := (reg_const (W x)).mul (reg_next I a k (T x))
    obtain ⟨u, hu, h⟩ := choose_date k ht (reg_sum (s := b) fun x _ ↦ hr x)
    obtain ⟨e, he⟩ := ih (b.sigma T) (fun p ↦ (T p.1).erase p.2)
      (fun p ↦ W p.1 * pass I a p.2 u) (l + 1) u hu.2 (by
        intro p hp
        obtain ⟨hx, hi⟩ := mem_sigma.mp hp
        rw [card_erase_of_mem hi, hc _ hx, Nat.succ_sub_one])
    rw [sum_sigma, sum_sigma] at he
    obtain ⟨f, hf⟩ := next_bound I a b T W k l hc u hu.2 e he
    refine ⟨f, ?_⟩
    have h' := h _ hf
    rw [intervalIntegral.integral_finsetSum (fun x _ ↦ (hr x).int _ _)] at h'
    simp only [intervalIntegral.integral_const_mul] at h'
    exact h'

/-- An independent-date rule on a finite-support instance can be matched
or beaten by one table indexed by position, identity and value. -/
theorem date_to_position :
    ∃ e : FirstEligible n, payment I a ≤ reward I (first e) := by
  obtain ⟨e, he⟩ := ordered_le_run I a n ({()} : Finset Unit)
    (fun _ ↦ univ) (fun _ ↦ 1) 0 0 zero_lt_one (by simp)
  refine ⟨e, ?_⟩
  rw [payment_ordered, reward, play_eq_run]
  simpa using he

end ProphetSeparation.Date

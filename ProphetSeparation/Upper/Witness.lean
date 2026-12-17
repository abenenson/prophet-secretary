module

public import ProphetSeparation.Upper.Homogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A rare jackpot and a list of intermediate offers

Each of the `N` independent competitors offers each listed value at probability
`p / N`, and a jackpot `K` at probability `1 / (N * K)`. Repeated prices contribute
separate mass. `witness_prophet` and `step_bound` apply uniformly to this family.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Upper

open Finset

/-- Sum over a price list, retaining multiplicities. -/
def total (f : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | x :: xs => f x + total f xs

/-- Stream gain including an upper allowance for a unit-mean jackpot. -/
def gain (p : ℝ) (vs : List ℝ) (w y : ℝ) : ℝ :=
  w + p * total (fun v ↦ max (w * v - y) 0) vs

/-- Common parameters of a homogeneous family. -/
structure Profile where
  a : ℝ
  p : ℝ
  vs : List ℝ
  base : 0 ≤ a
  rate : 0 ≤ p
  ordered : Ordered (3 / 2) a vs
  sparse : vs.length * p ≤ 1 / 2

theorem Ordered.mem {b u x : ℝ} {vs : List ℝ} (h : Ordered u b vs) (hx : x ∈ vs) :
    b ≤ x ∧ x ≤ u := by
  induction vs generalizing b with
  | nil => simp at hx
  | cons v vs ih =>
    obtain ⟨hb, ho⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨hb, ?_⟩
      clear ih hb hx
      induction vs generalizing x with
      | nil => exact ho
      | cons v vs ih => exact ho.1.trans (ih ho.2)
    · obtain ⟨h₁, h₂⟩ := ih ho hx
      exact ⟨hb.trans h₁, h₂⟩

theorem total_nonneg {f : ℝ → ℝ} {vs : List ℝ} (hf : ∀ v ∈ vs, 0 ≤ f v) :
    0 ≤ total f vs := by
  induction vs with
  | nil => exact le_rfl
  | cons v vs ih =>
    exact add_nonneg (hf v List.mem_cons_self) (ih fun x hx ↦ hf x (List.mem_cons_of_mem _ hx))

theorem total_const (c : ℝ) (vs : List ℝ) : total (fun _ ↦ c) vs = vs.length * c := by
  induction vs with
  | nil => simp [total]
  | cons v vs ih => simp [total, ih, add_mul, add_comm]

theorem total_sub (f : ℝ → ℝ) (c : ℝ) (vs : List ℝ) :
    total (fun v ↦ f v - c) vs = total f vs - vs.length * c := by
  induction vs with
  | nil => simp [total]
  | cons v vs ih =>
    simp only [total, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

private theorem sum_atoms (S : Finset ℝ) (f : ℝ → ℝ) (vs : List ℝ)
    (hs : ∀ v ∈ vs, v ∈ S) :
    (∑ z ∈ S, total (fun v ↦ if v = z then 1 else 0) vs * f z) = total f vs := by
  induction vs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq,
      ite_eq_left (hs x List.mem_cons_self)]
    exact congrArg (f x + ·) (ih fun v hv ↦ hs v (List.mem_cons_of_mem _ hv))

namespace Profile

variable (D : Profile) {N : ℕ} {K : ℝ}

/-- Residual probability assigned to zero. -/
def residual (N : ℕ) (K : ℝ) : ℝ :=
  1 - (1 / K + D.vs.length * D.p) / N

/-- Individual mass including every occurrence of a price. -/
def mass (N : ℕ) (K z : ℝ) : ℝ :=
  (if 0 = z then D.residual N K else 0) +
  (if K = z then 1 / K / N else 0) +
  D.p / N * total (fun v ↦ if v = z then 1 else 0) D.vs

private theorem mass_sum (N : ℕ) (K : ℝ) (f : ℝ → ℝ) :
    (∑ z ∈ insert 0 (insert K D.vs.toFinset), D.mass N K z * f z) =
      D.residual N K * f 0 + 1 / K / N * f K + D.p / N * total f D.vs := by
  simp only [mass, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq,
    mem_insert, true_or, or_true, ite_true, mul_assoc, ← mul_sum]
  rw [sum_atoms _ _ _ (by simp; grind)]

variable (hN : 0 < N) (hK : 2 ≤ K)

include hN hK in
theorem residual_nonneg : 0 ≤ D.residual N K := by
  have hk : 0 < K := by linarith
  have h₁ : 1 / K ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hK
  have h₂ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact sub_nonneg.mpr ((div_le_one (by positivity : (0 : ℝ) < N)).mpr
    (by linarith [D.sparse]))

/-- One competitor, including all prices explicitly even if they coincide. -/
def competitor : Law where
  support := insert 0 (insert K D.vs.toFinset)
  mass := D.mass N K
  value_nonneg := by
    intro v hv
    simp only [mem_insert, List.mem_toFinset] at hv
    rcases hv with rfl | rfl | hv
    · exact le_rfl
    · linarith
    · exact D.base.trans (D.ordered.mem hv).1
  mass_nonneg := by
    intro v _
    have hk : 0 < K := by linarith
    exact add_nonneg (add_nonneg
      (by split; exact D.residual_nonneg hN hK; exact le_rfl) (by split <;> positivity))
      (mul_nonneg (div_nonneg D.rate (Nat.cast_nonneg _))
        (total_nonneg fun _ _ ↦ by split <;> simp))
  total := by
    have h := D.mass_sum N K (fun _ ↦ 1)
    rw [total_const] at h
    simp only [mul_one] at h
    rw [h, residual]
    ring

/-- Expectation written as increments over zero. -/
theorem mean_eq (f : ℝ → ℝ) :
    (D.competitor hN hK).mean f = f 0 + (1 / K * (f K - f 0) +
      D.p * total (fun v ↦ f v - f 0) D.vs) / N := by
  change (∑ z ∈ insert 0 (insert K D.vs.toFinset), D.mass N K z * f z) = _
  rw [D.mass_sum, residual, total_sub]
  ring

theorem step_bound {w y : ℝ} (hw : 0 ≤ w) (hy : 0 ≤ y) :
    step (D.competitor hN hK) w y ≤ y + gain D.p D.vs w y / N := by
  have hk : 0 < K := by linarith
  have e (x : ℝ) : max x y - y = max (x - y) 0 := by
    rw [← max_sub_sub_right, sub_self]
  rw [step, D.mean_eq]
  simp only [mul_zero, max_eq_right hy, e, gain]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right
    (add_le_add ?_ le_rfl) (Nat.cast_nonneg _))
  rw [one_div, inv_mul_le_iff₀ hk, mul_comm K]
  exact max_le (sub_le_self _ hy) (mul_nonneg hw hk.le)

private def hit (z v : ℝ) : ℝ := if v < z then 0 else 1

private theorem hit_nonneg (z v : ℝ) : 0 ≤ hit z v := by
  unfold hit
  split <;> simp

private theorem hit_mass (z : ℝ) :
    (N : ℝ) * (1 - miss (D.competitor hN hK) z) =
      N * D.residual N K * hit z 0 + 1 / K * hit z K + D.p * total (hit z) D.vs := by
  have e (L : Law) : 1 - miss L z = L.mean (hit z) := by
    rw [← L.total, miss, Law.mean, Law.mean, ← sum_sub_distrib]
    exact sum_congr rfl fun v _ ↦ by by_cases h : v < z <;> simp [hit, h]
  rw [e, Law.mean]
  change (N : ℝ) * (∑ v ∈ insert 0 (insert K D.vs.toFinset), D.mass N K v * hit z v) = _
  rw [D.mass_sum]
  have hk : 0 < K := by linarith
  field_simp

theorem jackpot_tail :
    1 / K ≤ N * (1 - miss (D.competitor hN hK) K) := by
  rw [D.hit_mass, show hit K K = 1 by simp [hit], mul_one]
  exact (le_add_of_nonneg_left (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (D.residual_nonneg hN hK)) (hit_nonneg K 0))).trans
    (le_add_of_nonneg_right (mul_nonneg D.rate (total_nonneg fun _ _ ↦ hit_nonneg _ _)))

private theorem tails_of_total {vs : List ℝ} {L : Law} {b p : ℝ}
    (hp : 0 ≤ p) (ho : Ordered (3 / 2) b vs)
    (h : ∀ v, p * total (hit v) vs ≤ N * (1 - miss L v)) : Tails L N p vs := by
  induction vs generalizing b with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨_, ho⟩ := ho
    constructor
    · have e : total (hit v) (v :: vs) = (vs.length + 1 : ℕ) := by
        have r (ys : List ℝ) (hys : ∀ z ∈ ys, v ≤ z) :
            total (hit v) ys = (ys.length : ℝ) := by
          induction ys with
          | nil => simp [total]
          | cons z zs ih =>
            simp [total, hit, not_lt.mpr (hys z List.mem_cons_self),
              ih (fun t ht ↦ hys t (List.mem_cons_of_mem _ ht)), add_comm]
        exact r _ (by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact le_rfl
          · exact (ho.mem hz).1)
      simpa only [e, mul_comm p] using h v
    · exact ih ho fun z ↦ (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (hit_nonneg z v)) hp).trans (h z)

theorem tails : Tails (D.competitor hN hK) N D.p D.vs := by
  apply tails_of_total D.rate D.ordered
  intro z
  rw [D.hit_mass]
  have hk : 0 < K := by linarith
  exact le_add_of_nonneg_left (add_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (D.residual_nonneg hN hK)) (hit_nonneg _ _))
    (mul_nonneg (by positivity) (hit_nonneg _ _)))

/-- The finite instance indexed by competitor count and jackpot size. -/
def witness : Instance (N + 1) := game D.a D.base (D.competitor hN hK) N

/-- Common prophet lower bound for the finite witnesses. -/
theorem witness_prophet :
    D.a + income D.p D.a D.vs + (K - 3 / 2) / (K + 1) ≤ prophet (D.witness hN hK) := by
  unfold witness
  rw [← floorValue_price]
  exact floorValue_income _ _ _ D.ordered (D.tails hN hK)
    fun _ hz ↦ jackpot_bonus _ _ _ (by linarith) (by linarith) hz (D.jackpot_tail hN hK)

end Profile

end ProphetSeparation.Upper

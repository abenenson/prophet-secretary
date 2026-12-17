module

public import ProphetSeparation.Sharp.Data
public import ProphetSeparation.Conflict.Block
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower bound on the prophet

The independent named offer contributes its excess above the sure price
when every ordinary offer misses. Rounded binary powering bounds this
probability from below. All other configurations use the old benchmark.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Sharp

open Upper Finset

theorem ordinary_income : 0.13579537 ≤ income D.p D.a D.vs := by
  have hq : Real.exp (-unit grid.den grid.num) ≤ unit grid.S 118792747285052 := by
    apply taylor_upper (by unfold unit; positivity) 7
    change 1 ≤ unit S _ * ∑ i ∈ range 7, unit 40 1 ^ i / (i.factorial : ℝ)
    norm_num [unit, S, Finset.sum_range_succ, Nat.factorial]
  have h : 2014556904838800000000000000 ≤
      (replay grid.S 118792747285052 grid.base grid.tree.prices).2 := by decide +kernel
  refine le_trans ?_ (Grid.income_le valid hq h)
  change _ ≤ _ / (S : ℝ)^2
  norm_num [S]

/-- The residual term alone gives a lower bound on the mass at zero. -/
theorem ordinary_lower (f : ℝ → ℝ) (hf : ∀ v, 0 ≤ f v) (h0 : f 0 = 1) :
    0.999999996999999999999999 ≤ ordinary.mean f := by
  rw [ordinary, D.mean_eq, h0, total_sub, count, rate]
  have h := total_nonneg (vs := D.vs) (fun v _ ↦ hf v)
  have hk' := hf K
  norm_num [N, K] at hk' ⊢
  linarith only [h, hk']

private theorem ordinary_miss : 0.74081822 ≤ miss ordinary D.a ^ N := by
  let b : Conflict.Block := ⟨999999996999999999999999, 0, 0, 0, 0, 0, 0⟩
  have h : Conflict.val b.f ≤ miss ordinary D.a := by
    refine le_trans ?_ (ordinary_lower (fun v ↦ if v < D.a then 1 else 0)
      (fun v ↦ by split <;> norm_num) (by norm_num [sure_price]))
    norm_num [b, Conflict.val, Conflict.scale, unit]
  have h' : 740818220000000000000000 ≤ (b.jump 27 N).f := by decide +kernel
  refine le_trans ?_ ((Conflict.Block.jump_le b (bits := 27) (n := N) (by decide)).trans
    (pow_le_pow_left₀ (Conflict.nn _) h _))
  exact le_trans (by norm_num [unit, Conflict.scale])
    (unit_mono (S := Conflict.scale) h')

private theorem named_bonus (x : ℝ) (ha : 0 ≤ x)
    (L H : Law) (n : ℕ) :
    prophet (game x ha L n) +
      miss L x ^ n * H.mean (fun v ↦ max (v-x) 0) ≤
      prophet (Date.plus (game x ha L n) H) := by
  let I := game x ha L n
  let J := Date.plus I H
  let bonus := fun v ↦ max (v-x) 0
  have hs : univ \ univ.map (Fin.succEmb (n+1)) = ({0} : Finset (Fin (n+1+1))) := by
    ext i
    cases i using Fin.cases <;> simp [Fin.succEmb]
  have eq (F : (Fin (n+1) → ℝ) → ℝ) (q : ℝ → ℝ) :
      joint J (fun v ↦ F (fun i ↦ v i.succ) * q (v 0)) = joint I F * H.mean q := by
    have e := Date.joint_project I J (Fin.succEmb (n+1)) (fun _ v ↦ v)
      (by simp [J]) (by simp [J]) F (fun _ ↦ q)
    simp only [hs, prod_singleton, J, Date.plus_zero] at e
    exact e
  have e₁ := eq best (fun _ ↦ 1)
  simp only [Date.mean_const, mul_one] at e₁
  have e₂ := eq (noHit x) bonus
  rw [show joint I (noHit x) = _ from noHit_eq x ha L n x] at e₂
  have hadd (f g : (Fin (n+1+1) → ℝ) → ℝ) :
      joint J f + joint J g = joint J (fun y ↦ f y + g y) := by
    simp only [joint, mul_add, sum_add_distrib]
  rw [prophet, ← e₁, ← e₂, hadd]
  refine joint_mono _ fun y hy ↦ ?_
  have htop : ∀ j, y j ≤ best y := fun j ↦ by
    rw [best, dite_eq_left ⟨0, mem_univ _⟩]
    exact le_sup' y (mem_univ j)
  have hold : best (fun i : Fin (n+1) ↦ y i.succ) ≤ best y := by
    rw [best, dite_eq_left ⟨0, mem_univ _⟩]
    exact sup'_le _ _ fun j _ ↦ htop _
  by_cases h : ∀ i ∈ (univ : Finset (Fin (n+1))).erase 0, y i.succ < x
  · have hbase : best (fun i : Fin (n+1) ↦ y i.succ) ≤ x := by
      rw [best, dite_eq_left ⟨0, mem_univ _⟩]
      refine sup'_le _ _ fun j _ ↦ ?_
      by_cases hj : j = 0
      · subst j
        exact le_of_eq (by
          simpa only [J, I, Date.plus_succ, game, ite_true, sure, mem_singleton]
            using hy (Fin.succ 0))
      · have hz := h j (mem_erase.mpr ⟨hj, mem_univ _⟩)
        exact hz.le
    have e : noHit x (fun i : Fin (n+1) ↦ y i.succ) = 1 :=
      prod_eq_one fun j hj ↦ ite_eq_left (h j hj)
    rw [e, one_mul, show bonus (y 0) = max (y 0 - x) 0 from rfl, add_max]
    exact max_le (by linarith only [hbase, htop 0]) (by simpa using hold)
  push Not at h
  obtain ⟨j,hj,hv⟩ := h
  have e : noHit x (fun i : Fin (n+1) ↦ y i.succ) = 0 :=
    prod_eq_zero hj (ite_eq_right (not_lt.mpr hv))
  rw [e, zero_mul, add_zero]
  exact hold

theorem named_excess :
    named.mean (fun v ↦ max (v-D.a) 0) = 0.129 * (459 / 1218) := by
  rw [sure_price, mean_named _ (by norm_num)]
  norm_num [weigh, marks, unit, S]

/-- Prophet lower certificate for the two-named-label game. -/
theorem benchmark : 1.992827 ≤ prophet twoNamed := by
  refine le_trans ?_ (named_bonus D.a D.base ordinary named N)
  rw [named_excess]
  refine le_trans ?_ (add_le_add (D.witness_prophet hn hk)
    (mul_le_mul_of_nonneg_right ordinary_miss (by norm_num : (0:ℝ) ≤ 0.129 * (459 / 1218))))
  have hi := ordinary_income
  rw [sure_price] at hi ⊢
  norm_num [K]
  linarith only [hi]

theorem named_mass :
    named.mean (fun v ↦ if 0 < v then 1 else 0) = 0.129 := by
  rw [mean_named _ (by simp)]
  norm_num [weigh, marks, unit, S]

/-- Each offer in `twoNamed` has at most one possible nonzero value or
takes a positive value with probability at most `1/10`. -/
theorem in_class (i : Fin (N+1+1)) :
    (∃ x : ℝ, 0 ≤ x ∧ ∀ v ∈ (twoNamed i).support, v = 0 ∨ v = x) ∨
    (twoNamed i).mean (fun v ↦ if 0 < v then 1 else 0) ≤ 1/10 := by
  cases i using Fin.cases with
  | zero =>
    left
    refine ⟨unit S 145900000000000, by unfold unit; positivity, ?_⟩
    simp [twoNamed, named, supp, marks]
  | succ j =>
    rw [twoNamed, Date.plus_succ, Profile.witness, game]
    split
    · exact Or.inl ⟨D.a, D.base, by simp [sure]⟩
    · right
      have h := ordinary_lower (fun v ↦ 1 - if 0 < v then 1 else 0)
        (fun v ↦ by split <;> norm_num) (by norm_num)
      have e : ordinary.mean (fun v ↦ 1 - if 0 < v then 1 else 0) =
          1 - ordinary.mean (fun v ↦ if 0 < v then 1 else 0) := by
        simp only [Law.mean, mul_sub, mul_one, sum_sub_distrib, Law.total]
      rw [e] at h
      change ordinary.mean _ ≤ _
      linarith only [h]

end ProphetSeparation.Sharp

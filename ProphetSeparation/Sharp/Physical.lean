module

public import ProphetSeparation.Sharp.Labels
public import ProphetSeparation.Sharp.Sweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The date payment on the two-named-label game

Subtract the sure price at each trigger. All remaining types have
nonnegative excess, after suppressing acceptance at zero. The survival
of the sure offer is therefore bounded by the latest possible opening
with its given terminal survival. The Bernoulli label keeps its actual
eligibility function throughout.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Sharp

open Finset Upper Date MeasureTheory
open Window (stock_le_one stock_zero density_insert)
open Wait (trigger flow reg_flow)
open Set (Icc Ici)

variable {n : ℕ} {I : Instance n} {a : Rule n}

/-- A partition into the two named labels and a homogeneous population. -/
structure Labels (I : Instance n) where
  sureId : Fin n
  markId : Fin n
  group : Finset (Fin n)
  apart : sureId ∉ insert markId group
  outside : markId ∉ group
  all : insert sureId (insert markId group) = univ
  one : I sureId = sure D.a D.base
  second : I markId = named
  count : group.card = N
  draws : ∀ i ∈ group, I i = ordinary

namespace Labels

/-- The six physical processes associated to the given date tests. -/
def market (g : Labels I) (a : Rule n) : Market where
  C := stock I a g.group
  H := survive I a g.markId
  P := density I a g.group
  G := flow I a g.group
  R := price I a g.markId
  F := trigger I a g.markId

variable (g : Labels I)

theorem valid_market (ha : ∀ i t, a.accept i 0 t = 0) : (g.market a).Valid where
  c := cont_stock I a g.group
  h := cont_survive I a g.markId
  c0 := stock_zero I a g.group
  h0 := by simp [market, survive_eq, gone_zero]
  dc t := by
    have h := (Wait.flow_deriv I a g.group t).const_sub (1:ℝ)
    simp only [sub_sub_cancel] at h
    exact h
  dh := trigger_deriv I a g.markId
  cn _ ht := stock_nn I a g.group ht
  band _ ht := named_survive ha ht g.second
  core _ ht := aggregate ha _ g.count g.draws ht
  mark t _ w y _ hy := mark_price g.second t w y hy
  reg := by
    have hr : Regular (trigger I a g.markId) := reg_mean _ fun v _ ↦ a.reg g.markId v
    exact ((regular_of_continuous (cont_survive I a g.markId)).mul
      ((reg_density I a g.group).sub ((reg_const _).mul (reg_flow I a g.group)))).add
        ((regular_of_continuous (cont_stock I a g.group)).mul
          ((reg_price I a g.markId).sub ((reg_const _).mul hr)))

private theorem gain_bound : gain D.p D.vs 1 D.a ≤ 1.5 := by
  have he := Upper.total_bound (vs := D.vs) (f := fun v ↦ max (1*v - D.a) 0)
    (g := fun _ ↦ 0) (c := 3/2) (fun v hv ↦
      max_le (by linarith [(D.ordered.mem hv).2, D.base]) (by norm_num))
  rw [Upper.total_const, Sharp.count] at he
  rw [gain, rate]
  linarith

theorem excess_upper (ha : ∀ i t, a.accept i 0 t = 0) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (g.market a).excess t ≤ 2 := by
  let m := g.market a
  have V := g.valid_market ha
  have h := V.core t ht 1 D.a zero_le_one D.base
  have j := V.mark t ht 1 D.a zero_le_one D.base
  have hc : m.C t ≤ 1 := stock_le_one _ _ _ ht.1 ht.2
  have hn : 0 ≤ m.C t := V.cn t ht
  have hh : m.H t ∈ Icc (0.8:ℝ) 1 := V.band t ht
  have e : m.P t - D.a*m.G t ≤ 1.6 := by
    rw [one_mul] at h
    refine h.trans ?_
    apply le_trans (mul_le_of_le_one_left (mul_nonneg (by norm_num)
      (D.gain_nonneg D.a zero_le_one)) hc)
    linarith only [gain_bound]
  have f : m.R t - D.a*m.F t ≤ 0.1 := by
    simp only [one_mul] at j
    refine j.trans ?_
    rw [← mean_named _ (by simp [D.base]), named_excess]
    norm_num
  unfold Market.excess
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left e (by linarith [hh.1]))
    (mul_le_mul_of_nonneg_left f hn)) (by linarith [hh.2])

private theorem label_nn (ha : ∀ i t, a.accept i 0 t = 0) (i : Fin n)
    (hi : I i = named ∨ I i = ordinary) (t : ℝ) :
    0 ≤ price I a i t - D.a * trigger I a i t := by
  rw [← one_mul (price I a i t), linear_pay]
  refine mean_nn _ fun v hv ↦ ?_
  have h : v = 0 ∨ D.a ≤ v := by
    rcases hi with h | h
    · rw [h] at hv
      simp [named, supp, marks] at hv
      exact hv.imp_right fun e ↦ by rw [e, sure_price]; norm_num [unit, S]
    · rw [h] at hv
      change v ∈ insert 0 (insert K D.vs.toFinset) at hv
      rw [mem_insert, mem_insert, List.mem_toFinset] at hv
      exact hv.imp_right fun e ↦ e.elim
        (fun h ↦ by rw [h, sure_price]; norm_num [K]) (fun h ↦ (D.ordered.mem h).1)
  rcases h with rfl | h
  · simp [ha]
  rw [one_mul]
  exact mul_nonneg (sub_nonneg.mpr h) (a.bounds i v t).1

theorem excess_nonneg (ha : ∀ i t, a.accept i 0 t = 0) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ (g.market a).excess t := by
  have h := g.valid_market ha
  refine add_nonneg (mul_nonneg (le_trans (by norm_num) (h.band t ht).1) ?_)
    (mul_nonneg (h.cn t ht) (label_nn ha _ (Or.inl g.second) t))
  change 0 ≤ density I a g.group t - D.a * flow I a g.group t
  rw [density, flow, mul_sum, ← sum_sub_distrib]
  refine sum_nonneg fun i hi ↦ ?_
  rw [← mul_assoc, ← sub_mul]
  exact mul_nonneg (label_nn ha i (Or.inr (g.draws i hi)) t) (stock_nn I a _ ht)

private theorem flow_cons (I : Instance n) (a : Rule n) (i : Fin n) {U : Finset (Fin n)}
    (hi : i ∉ U) (t : ℝ) :
    flow I a (insert i U) t = trigger I a i t * stock I a U t + survive I a i t * flow I a U t := by
  rw [flow, sum_insert hi, erase_insert hi, flow, mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun j hj ↦ ?_)
  rw [erase_insert_of_ne (ne_of_mem_of_not_mem hj hi).symm, stock,
    prod_insert (notMem_mono (erase_subset _ _) hi), stock, mul_left_comm]

theorem net (a : Rule n) (t : ℝ) :
    density I a univ t - D.a * flow I a univ t =
      survive I a g.sureId t * (g.market a).excess t := by
  have h : price I a g.sureId t = D.a * trigger I a g.sureId t := by
    simp [price, trigger, g.one, sure, Law.mean]
  rw [← g.all, density_insert I a _ g.apart, flow_cons I a _ g.apart,
    density_insert I a _ g.outside, flow_cons I a _ g.outside, h]
  simp only [Market.excess, market]
  ring

include g in
theorem payment_le (ha : ∀ i t, a.accept i 0 t = 0) :
    payment I a ≤ val Cover.bound := by
  let m := g.market a
  let r := survive I a g.sureId 1
  have hm := g.valid_market ha
  have hr : r ∈ Icc (0:ℝ) 1 := by simpa [r] using survive_mem I a g.sureId zero_le_one
  have he : stock I a univ 1 = r*(m.C 1*m.H 1) := by
    rw [← g.all, stock, prod_insert g.apart, prod_insert g.outside, mul_comm (survive _ _ _ 1)]
    simp only [r, m, market, stock]
    ring
  have hi := intervalIntegral.integral_mono_on zero_le_one
    (((reg_density I a univ).int 0 1).sub (((reg_flow I a univ).int 0 1).const_mul D.a))
    ((Market.regular hm r).int 0 1) (fun t ht ↦ by
      change density I a univ t - D.a * flow I a univ t ≤ _
      rw [g.net]
      refine mul_le_mul_of_nonneg_right (le_min (survive_mem I a _ ht.1).2 ?_)
        (g.excess_nonneg ha t ht)
      unfold r
      rw [survive_eq, survive_eq]
      linarith only [(gone_diff I a g.sureId ht.2).1])
  rw [intervalIntegral.integral_sub ((reg_density I a univ).int 0 1)
      (((reg_flow I a univ).int 0 1).const_mul D.a),
    intervalIntegral.integral_const_mul, Wait.integral_flow I a univ zero_le_one,
    stock_zero, he, ← payment_eq] at hi
  have h := Market.ceiling hm (g.excess_upper ha) hr
  change D.a - D.a*r*(m.C 1*m.H 1) + (∫ t in (0:ℝ)..1, m.bill r t) ≤ _ at h
  linarith only [hi, h]

end Labels

end ProphetSeparation.Sharp

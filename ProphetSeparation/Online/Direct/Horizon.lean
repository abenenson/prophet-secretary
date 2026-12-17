module

public import ProphetSeparation.Online.Direct.Game
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A short horizon suffices

A potential made from the sum of gains and the probability of passing the
next offer bounds the loss from discarding a short terminal block. All
prices and gains are normalized by the same-instance online optimum.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Online.Direct

open Finset Real Phase Flags PolyMemory
open scoped BigOperators

variable {n : ℕ} {S : Finset (Fin n)}

namespace Horizon

variable (m : Phase.Market n)

/-- Strict tail at a normalized threshold. -/
def p (x : ℝ) (i : Fin n) := tail (m.I i) (x * m.o)

/-- Total gain above x on the remaining labels. -/
def Q (S : Finset (Fin n)) (x : ℝ) := ∑ i ∈ S, m.G i x

/-- Expected number of offers strictly above x. -/
def Z (S : Finset (Fin n)) (x : ℝ) := ∑ i ∈ S, p m x i

/-- Potential before truncating the error to its positive part. -/
def H (S : Finset (Fin n)) (η : ℝ) :=
  let x := m.V S - η
  (Q m S x * exp (-Z m S x)) ^ ((3 : ℝ)⁻¹)

theorem mem (x i) : p m x i ∈ Set.Icc (0 : ℝ) 1 := tail_mem ..

theorem p_anti (i) {x y} (h : x ≤ y) : p m y i ≤ p m x i :=
  tail_anti _ (mul_le_mul_of_nonneg_right h m.pos.le)

theorem p_le (x i) : p m x i ≤ m.prob x i := by
  refine sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left ?_ ((m.I i).mass_nonneg v hv)
  dsimp
  split_ifs <;> linarith

private theorem gain_diff (i) {x y} (h : x ≤ y) :
    m.G i x - m.G i y ≤ (y-x) * p m x i := by
  rw [Phase.Market.G, Phase.Market.G, ← sub_div, div_le_iff₀ m.pos, mul_right_comm]
  unfold gain p tail Law.mean
  rw [← sum_sub_distrib, mul_sum]
  have hm := mul_le_mul_of_nonneg_right h m.pos.le
  refine sum_le_sum fun v hv ↦ ?_
  rw [← mul_sub, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ((m.I i).mass_nonneg _ hv)
  dsimp
  simp only [max_def]
  split_ifs <;> linarith

private theorem support (i x y) : (x-y) * m.prob x i ≤ m.G i y := by
  rw [Phase.Market.G, le_div_iff₀ m.pos, mul_right_comm]
  unfold gain Phase.Market.prob qual Law.mean
  rw [mul_sum]
  refine sum_le_sum fun v hv ↦ ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ((m.I i).mass_nonneg _ hv)
  dsimp
  split <;> linarith [le_max_left v (y*m.o), le_max_right v (y*m.o)]

variable (G : Game n)

/-- The first k offers can be tested at z even without immediate cash. -/
theorem test {k : ℕ} (hk : k + G.b ≤ S.card) (hk0 : 0 < k) (z : ℝ) :
    z * (1 - 𝔼 R ∈ S.powersetCard k, G.m.miss z R) ≤ G.m.bell G.V S := by
  induction k generalizing S with
  | zero => omega
  | succ k ih =>
    have hn : S.Nonempty := card_pos.mp (by omega)
    rw [← first_sample S k, ← expect_const hn (1 : ℝ), ← expect_sub_distrib, mul_expect]
    refine expect_le_expect fun i hi ↦ ?_
    have he (R) (hr : R ∈ (S.erase i).powersetCard k) :
        G.m.miss z (insert i R) = (1 - G.m.prob z i) * G.m.miss z R := by
      rw [Phase.Market.miss, prod_insert (insert_sample hi hr).1]
      rfl
    rw [expect_congr rfl he, ← mul_expect, Phase.Market.update, Phase.Market.step]
    have hch : z * (1 - 𝔼 R ∈ (S.erase i).powersetCard k, G.m.miss z R) ≤
        G.V (S.erase i) := by
      by_cases h : k = 0
      · simpa [h, powersetCard_zero, Phase.Market.miss] using G.nonneg (S.erase i)
      have hcard := card_erase_add_one hi
      exact (ih (by omega) (by omega)).trans (G.dominates (by omega))
    linarith only [mul_le_mul_of_nonneg_left hch (sub_nonneg.mpr (G.m.prob_mem z i).2),
      support G.m i z (G.V (S.erase i))]

private theorem Q_nn (S x) : 0 ≤ Q m S x := by
  refine sum_nonneg fun i _ ↦ div_nonneg ?_ m.pos.le
  exact sum_nonneg fun v hv ↦ mul_nonneg ((m.I i).mass_nonneg _ hv)
    (sub_nonneg.mpr (le_max_right ..))

private theorem Z_nn (S x) : 0 ≤ Z m S x := sum_nonneg fun i _ ↦ (mem m x i).1

private theorem Q_bound {x} (hx : 0 ≤ x) : Q m S x ≤ 1 + Z m S x := by
  have ht : Q m S 1 ≤ 1 :=
    (sum_le_univ_sum_of_nonneg fun i ↦ (m.G_mem i zero_le_one).1).trans m.total_one
  rcases le_total x 1 with h|h
  · have hs : Q m S x - Q m S 1 ≤ (1 - x) * Z m S x := by
      rw [Q, Q, Z, ← sum_sub_distrib, mul_sum]
      exact sum_le_sum fun i _ ↦ gain_diff m i h
    linarith only [ht, hs, mul_nonneg hx (Z_nn m S x)]
  · exact (sum_le_sum fun i _ ↦ m.anti i h).trans
      (ht.trans (le_add_of_nonneg_right (Z_nn m S x)))

private theorem H_nn (S η) : 0 ≤ H m S η :=
  Real.rpow_nonneg (mul_nonneg (Q_nn ..) (exp_pos _).le) _

private theorem cube (S η) : H m S η ^ 3 =
    Q m S (m.V S - η) * exp (-Z m S (m.V S - η)) := by
  simpa only [H, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
    (mul_nonneg (Q_nn m S (m.V S - η)) (exp_pos (-Z m S (m.V S - η))).le)
    (by decide : 3 ≠ 0)

private theorem H_le {η} (hx : 0 ≤ m.V S - η) : H m S η ≤ 1 := by
  apply (pow_le_pow_iff_left₀ (H_nn ..) zero_le_one (by decide : 3 ≠ 0)).mp
  rw [cube, one_pow, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
  exact (Q_bound m hx).trans (by rw [add_comm]; exact add_one_le_exp _)

private theorem exp_loss {u : ℝ} (hu : 0 ≤ u) : u * exp (-u) ≤ 2/5 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have h := mul_le_mul (add_one_le_exp (u - 1)) exp_one_gt_d9.le
    (by norm_num : (0 : ℝ) ≤ 2.7182818283) (exp_pos _).le
  rw [← exp_add, sub_add_cancel] at h
  linarith

private theorem tilt {r a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hr : r ≤ 1-a) :
    2 * r * exp (a/2) ≤ 2-a := by
  rw [← neg_neg (a/2), exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith only [hr, sq_nonneg a, mul_le_mul_of_nonneg_left (add_one_le_exp (-(a/2)))
    (show 0 ≤ 2-a by linarith [ha.2])]

private theorem adjusted {r a q g d z u w : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hr : 0 ≤ r) (hra : r ≤ 1-a) (hq : g ≤ q) (hd : 0 ≤ d) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hw : w ≤ q-g + d*(z-a+u)) :
    r * exp (-u) * w ≤ q-g + r*d*(z+2/5) := by
  have he : exp (-u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hp : r * exp (-u) ≤ 1 := by
    exact (mul_le_of_le_one_right hr he).trans (by linarith [ha.1])
  have ht : exp (-u) * (z-a+u) ≤ z+2/5 := by
    linarith only [exp_loss hu, mul_le_of_le_one_left hz he, mul_nonneg (exp_pos (-u)).le ha.1]
  linarith only [mul_le_mul_of_nonneg_left hw (mul_nonneg hr (exp_pos (-u)).le),
    mul_le_of_le_one_left (sub_nonneg.mpr hq) hp,
    mul_le_mul_of_nonneg_left ht (mul_nonneg hr hd)]

private theorem amgm {A B q w z a u : ℝ} (hq : 0 < q) (hB : 0 ≤ B)
    (hA : A^3 = q * exp (-z)) (hb : B^3 = w * exp (-(z-a+u))) :
    3 * q * B ≤ (exp (-u) * w + 2 * exp (a/2) * q) * A := by
  have hp : 0 < A := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg A) h
    linarith only [this, hA, mul_pos hq (exp_pos (-z))]
  let y := exp (a/2) * A
  have hy : 0 < y := mul_pos (exp_pos _) hp
  have hc : q * B^3 = exp (-u) * w * A * y^2 := by
    unfold y
    rw [hb, mul_pow, sq (exp _), ← exp_add, show a/2+a/2 = a by ring]
    calc
      _ = exp (-u) * w * (q * exp (-z)) * exp a := by
        rw [show -(z-a+u) = -u + -z + a by ring, exp_add, exp_add]
        ring
      _ = _ := by rw [← hA]; ring
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hy)
  have h := mul_nonneg hq.le (mul_nonneg (sq_nonneg (B-y))
    (show 0 ≤ B + 2*y by positivity))
  rw [show (exp (-u) * w + 2 * exp (a/2) * q) * A =
    exp (-u) * w * A + 2 * q * y by unfold y; ring]
  linarith only [h, hc]

/-- Continuation coefficient evaluated at the shifted child value. -/
def r (η : ℝ) (S : Finset (Fin n)) (i : Fin n) := 1 - p m (m.V (S.erase i) - η) i

private theorem r_nn (η S i) : 0 ≤ r m η S i := sub_nonneg.mpr (mem m _ _).2

private theorem drops {η : ℝ} (hη : 0 ≤ η) :
    ∑ i ∈ S, r m η S i * m.drop S i ≤ Q m S (m.V S - η) := by
  have h (i) (_ : i ∈ S) :
      r m η S i * m.drop S i ≤ m.G i (m.V S - η) + m.drop S i -
        m.G i (m.V (S.erase i)) := by
    have hx := m.V_le (erase_subset i S)
    have ha := gain_diff m i (sub_le_sub_right hx η)
    unfold r Phase.Market.drop
    linarith only [ha, m.anti i (sub_le_self (m.V (S.erase i)) hη)]
  have he : ∑ i ∈ S, m.drop S i = ∑ i ∈ S, m.G i (m.V (S.erase i)) := by
    have hh : (S.card : ℝ) * m.V S = ∑ i ∈ S, m.update m.V S i := by
      rw [← card_mul_expect]
      exact congrArg ((S.card : ℝ) * ·) (m.bell_eq S).symm
    simp only [Phase.Market.update, Phase.Market.step, sum_add_distrib] at hh
    rw [show m.drop S = fun i ↦ m.V S - m.V (S.erase i) by rfl,
      sum_sub_distrib, sum_const, nsmul_eq_mul, hh, add_sub_cancel_left]
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_sub_distrib, sum_add_distrib, he, add_sub_cancel_right]
  rfl

private theorem charge {η : ℝ} (hq : 0 < Q m S (m.V S - η)) (i) (hi : i ∈ S) :
    3 * Q m S (m.V S - η) * (r m η S i * H m (S.erase i) η) ≤
      (Q m S (m.V S - η) - m.G i (m.V S - η) +
        r m η S i * m.drop S i * (Z m S (m.V S - η) + 2/5) +
        (2 - p m (m.V S - η) i) * Q m S (m.V S - η)) * H m S η := by
  let x := m.V S - η
  let y := m.V (S.erase i) - η
  let a := p m x i
  let u := Z m (S.erase i) y - (Z m S x - a)
  have hxy : y ≤ x := sub_le_sub_right (m.V_le (erase_subset i S)) η
  have he : Z m S x - a = Z m (S.erase i) x := (sum_erase_eq_sub hi).symm
  have hu : 0 ≤ u := by
    unfold u
    rw [he]
    exact sub_nonneg.mpr (sum_le_sum fun j _ ↦ p_anti m j hxy)
  have hw : Q m (S.erase i) y ≤ Q m S x - m.G i x + m.drop S i * (Z m S x - a + u) := by
    rw [show Z m S x - a + u = Z m (S.erase i) y by unfold u; ring,
      show Q m S x - m.G i x = Q m (S.erase i) x from (sum_erase_eq_sub hi).symm]
    unfold Q Z
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ ↦ ?_
    unfold Phase.Market.drop
    dsimp only [x, y] at *
    linarith only [gain_diff m j hxy]
  have hr : r m η S i ≤ 1-a := sub_le_sub_left (p_anti m i hxy) _
  have hg : m.G i x ≤ Q m S x := by
    have hh := Q_nn m (S.erase i) x
    rw [Q, sum_erase_eq_sub hi] at hh
    exact sub_nonneg.mp hh
  have had := adjusted (mem m x i) (r_nn m η S i) hr hg (m.drop_nn S i) (Z_nn m S x) hu hw
  have hb : H m (S.erase i) η ^ 3 =
      Q m (S.erase i) y * exp (-(Z m S x - a + u)) := by
    rw [cube, show Z m S x - a + u = Z m (S.erase i) y by unfold u; ring]
  have ht := amgm hq (H_nn m _ _) (cube m S η) hb
  have he' := mul_le_mul_of_nonneg_right (tilt (mem m x i) hr) hq.le
  linarith only [mul_le_mul_of_nonneg_left ht (r_nn m η S i),
    mul_le_mul_of_nonneg_right (add_le_add had he') (H_nn m S η)]

private theorem drift {η : ℝ} (hη : 0 < η) (hx : 0 ≤ m.V S - η) :
    ∑ i ∈ S, r m η S i * H m (S.erase i) η ≤ (S.card - 1/5 : ℝ) * H m S η := by
  have hq : 0 < Q m S (m.V S - η) := by
    have ht := m.excess hx S
    unfold Q
    linarith
  have hs := sum_le_sum (charge m hq)
  rw [← mul_sum, ← sum_mul, sum_add_distrib, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, ← sum_mul, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at hs
  have he := mul_le_mul_of_nonneg_right (drops m (S := S) hη.le)
    (show 0 ≤ Z m S (m.V S - η) + 2/5 by have := Z_nn m S (m.V S - η); positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 3 * Q m S (m.V S - η))
  refine hs.trans ?_
  unfold Q Z at *
  linarith only [mul_le_mul_of_nonneg_right he (H_nn m S η)]

/-- Error relative to the shifted full-information benchmark. -/
def err (η : ℝ) (S : Finset (Fin n)) := max (G.m.V S - η - G.V S) 0

private theorem recur {η : ℝ} (hη : 0 < η) (hs : G.b < S.card) :
    S.card * err G η S ≤ ∑ i ∈ S, r G.m η S i * err G η (S.erase i) := by
  have he (i) (_ : i ∈ S) :
      G.m.update G.m.V S i - η - G.m.update G.V S i ≤
        r G.m η S i * err G η (S.erase i) := by
    let x := G.m.V (S.erase i) - η
    let y := G.V (S.erase i)
    have hx : G.m.update G.m.V S i - η ≤ G.m.step i x := by
      unfold Phase.Market.update Phase.Market.step x
      linarith only [G.m.anti i (sub_le_self (G.m.V (S.erase i)) hη.le)]
    refine (sub_le_sub_right hx _).trans ?_
    change G.m.step i x - G.m.step i y ≤ r G.m η S i * max (x-y) 0
    rcases le_total x y with h|h
    · exact (sub_nonpos.mpr (G.m.mono i h)).trans
        (mul_nonneg (r_nn ..) (le_max_right ..))
    rw [max_eq_left (sub_nonneg.mpr h)]
    have ha : (x-y)*p G.m x i ≤ G.m.G i y - G.m.G i x := by
      rw [Phase.Market.G, Phase.Market.G, ← sub_div, le_div_iff₀ G.m.pos, mul_right_comm]
      unfold gain p tail Law.mean
      rw [← sum_sub_distrib, mul_sum]
      refine sum_le_sum fun v hv ↦ ?_
      rw [← mul_sub, mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ ((G.m.I i).mass_nonneg _ hv)
      have hm := mul_le_mul_of_nonneg_right h G.m.pos.le
      dsimp
      simp only [max_def]
      split_ifs <;> linarith
    change G.m.step i x - G.m.step i y ≤ (1 - p G.m x i) * (x-y)
    unfold Phase.Market.step
    linarith only [ha]
  have hn : S.Nonempty := card_pos.mp (by omega)
  rw [← card_mul_expect]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply max_le
  · have ht := expect_le_expect he
    rw [expect_sub_distrib, expect_sub_distrib, expect_const hn] at ht
    change G.m.bell G.m.V S - η - G.m.bell G.V S ≤ _ at ht
    rw [G.m.bell_eq] at ht
    exact (sub_le_sub_left (G.dominates hs) _).trans ht
  · exact expect_nonneg fun i _ ↦ mul_nonneg (r_nn ..) (le_max_right ..)

private theorem base {η a : ℝ} (hη : 0 < η) (ha : 0 < a) (ha3 : a^3 = η)
    (hb : 0 < G.b) (hS : S.card = 2*G.b) (hx : 0 ≤ G.m.V S - η) :
    a * err G η S ≤ H G.m S η := by
  let x := G.m.V S - η
  have hq : η ≤ Q G.m S x := by
    have ht := G.m.excess hx S
    unfold Q x
    linarith
  have he : err G η S ≤ exp (-(Z G.m S x)/2) := by
    have ht := (test G (S := S) (k := G.b) (by omega) hb x).trans
      (G.dominates (by omega))
    have hsn : S.Nonempty := card_pos.mp (by omega)
    have hf := failed hsn (show G.b ≤ S.card by omega) (G.m.prob x)
      (fun i _ ↦ G.m.prob_mem x i)
    have hh : (G.b : ℝ)/S.card = 1/2 := by
      rw [hS, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
    rw [hh] at hf
    have hp : (𝔼 R ∈ S.powersetCard G.b, G.m.miss x R) ≤ exp (-(Z G.m S x)/2) := by
      refine hf.trans (exp_le_exp.mpr ?_)
      have hz : Z G.m S x ≤ ∑ i ∈ S, G.m.prob x i := sum_le_sum fun i _ ↦ p_le G.m x i
      linarith
    apply max_le _ (exp_pos _).le
    change x - G.V S ≤ _
    have hu : x ≤ 1 := (sub_le_self _ hη.le).trans (G.m.val_mem S).2
    linarith only [ht, mul_le_mul_of_nonneg_left hp hx,
      mul_le_of_le_one_left (exp_pos (-(Z G.m S x)/2)).le hu]
  refine (mul_le_mul_of_nonneg_left he ha.le).trans ?_
  apply (pow_le_pow_iff_left₀ (by positivity) (H_nn ..) (by decide : 3 ≠ 0)).mp
  rw [mul_pow, ha3, cube, ← exp_nat_mul]
  refine mul_le_mul hq (exp_le_exp.mpr ?_) (exp_pos _).le (hη.le.trans hq)
  change (↑(3 : ℕ) : ℝ) * (-(Z G.m S x)/2) ≤ -Z G.m S x
  push_cast
  linarith [Z_nn G.m S x]

private theorem factor {t : ℝ} (ht : 0 < t) :
    t + 1 ≤ (1 + 1/(5*t))^5 * t ∧ (1 + 1/(5*t)) * (t - 1/5) ≤ t := by
  constructor
  · have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1/(5*t) by
      linarith [show (0 : ℝ) < 1/(5*t) by positivity]) 5
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h ht.le)
    push_cast
    field_simp
    linarith
  · field_simp
    linarith

private theorem induction_bound {η a A : ℝ} (hη : 0 < η) (ha : 0 < a) (ha3 : a^3 = η)
    (hb : 0 < G.b) (hS : 2*G.b ≤ S.card) (hA : 0 ≤ A)
    (hscale : (2*G.b+1 : ℝ) ≤ A^5 * (S.card+1 : ℝ)) :
    a * err G η S ≤ A * H G.m S η := by
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    by_cases hx : G.m.V S - η ≤ 0
    · have h : G.m.V S - η - G.V S ≤ 0 := sub_nonpos.mpr (hx.trans (G.nonneg _))
      rw [err, max_eq_right h, mul_zero]
      exact mul_nonneg hA (H_nn ..)
    have ht : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
    rcases hS.eq_or_lt with hS|hS
    · have hu : 1 ≤ A := by
        rw [← hS, Nat.cast_mul, Nat.cast_ofNat] at hscale
        apply (pow_le_pow_iff_left₀ zero_le_one hA (by decide : 5 ≠ 0)).mp
        rw [one_pow]
        exact le_of_mul_le_mul_right ((one_mul _).le.trans hscale) (by positivity)
      exact (base G hη ha ha3 hb hS.symm (le_of_not_ge hx)).trans
        (le_mul_of_one_le_left (H_nn ..) hu)
    let B := A * (1 + 1/(5*S.card : ℝ))
    have hB : 0 ≤ B := by unfold B; positivity
    have h (i) (hi : i ∈ S) :
        a * (r G.m η S i * err G η (S.erase i)) ≤
          B * (r G.m η S i * H G.m (S.erase i) η) := by
      rw [mul_left_comm, mul_left_comm B]
      refine mul_le_mul_of_nonneg_left (ih _ (erase_ssubset hi) ?_ hB ?_) (r_nn ..)
      · have := card_erase_add_one hi
        omega
      · rw [← Nat.cast_succ, Nat.succ_eq_add_one, card_erase_add_one hi]
        unfold B
        rw [mul_pow, mul_assoc]
        exact hscale.trans (mul_le_mul_of_nonneg_left (factor ht).1 (by positivity))
    have hh := sum_le_sum h
    rw [← mul_sum, ← mul_sum] at hh
    apply le_of_mul_le_mul_left _ ht
    rw [mul_left_comm, mul_left_comm (S.card : ℝ) A]
    refine (mul_le_mul_of_nonneg_left (recur G hη (by omega)) ha.le).trans
      (hh.trans ((mul_le_mul_of_nonneg_left (drift G.m hη (le_of_not_ge hx)) hB).trans ?_))
    unfold B
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (factor ht).2 (H_nn ..)

private theorem no_cut (hb : G.b = 0) (S) : G.m.V S ≤ G.V S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simpa [Phase.Market.V, bestOf, bellman] using G.nonneg ∅
    rw [← G.m.bell_eq]
    refine le_trans ?_ (G.dominates (hb ▸ hs.card_pos))
    exact expect_le_expect fun i hi ↦ G.m.mono i (ih _ (erase_ssubset hi))

/-- Any cash game with this short terminal block starts within 2η of full value. -/
theorem short {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1)
    (hb : 3 * (G.b : ℝ) ≤ η^7 * n) : 1 - 2*η ≤ G.V univ := by
  have hp := hη.1
  by_cases hz : G.b = 0
  · have := no_cut G hz univ
    rw [G.m.V_full] at this
    linarith
  have hu : η^7 ≤ 1 := pow_le_one₀ hp.le hη.2
  have hS : 2 * G.b ≤ (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    have h : (2 : ℝ) * G.b ≤ n := by
      linarith [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) n) hu, Nat.cast_nonneg
        (α := ℝ) G.b]
    exact_mod_cast h
  let a := η ^ ((3 : ℝ)⁻¹)
  have ha : 0 < a := by unfold a; positivity
  have ha3 : a^3 = η := by
    simpa only [a, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hp.le (by decide : 3 ≠ 0)
  have ha1 : a ≤ 1 := (pow_le_pow_iff_left₀ ha.le zero_le_one (by decide : 3 ≠ 0)).mp
    (by rw [ha3, one_pow]; exact hη.2)
  have he : η^7 ≤ (η*a)^5 := by
    rw [← ha3, ← pow_mul, ← pow_succ, ← pow_mul]
    exact pow_le_pow_of_le_one ha.le ha1 (by decide)
  have hscale : (2*G.b + 1 : ℝ) ≤ (η*a)^5 * ((univ : Finset (Fin n)).card + 1 : ℝ) := by
    rw [card_univ, Fintype.card_fin]
    have h1 : (1 : ℝ) ≤ G.b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    exact (show (2*G.b + 1 : ℝ) ≤ η^7 * n by linarith).trans
      (mul_le_mul he (by linarith) (by positivity) (by positivity))
  have hh := induction_bound G hp ha ha3 (Nat.pos_of_ne_zero hz) hS
    (mul_pos hp ha).le hscale
  have hx : 0 ≤ G.m.V univ - η := by rw [G.m.V_full]; exact sub_nonneg.mpr hη.2
  have herr : err G η univ ≤ η := by
    apply le_of_mul_le_mul_left _ ha
    rw [mul_comm a η]
    exact hh.trans (mul_le_of_le_one_right (by positivity) (H_le G.m hx))
  unfold err at herr
  rw [G.m.V_full] at herr
  linarith [(le_max_left _ _).trans herr]

end Horizon
end ProphetSeparation.Online.Direct

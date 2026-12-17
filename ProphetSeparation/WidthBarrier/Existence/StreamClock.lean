module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A reciprocal speed bound for the stream clock

For `stream_clock`, a convex envelope on the unit interval is bounded in integral by a rational
trapezoid sum on a cubic mesh.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open Real MeasureTheory Set
namespace Clock

private def node (i : ℕ) : ℚ := ((i : ℚ) / 24)^3

private def height (i : ℕ) : ℚ :=
  let t := (24 - (i : ℚ)) / (24 + i)
  (344/1000 + node i * (1 + 6*(t + t^3/3)))⁻¹

private def area (i : ℕ) : ℚ :=
  (node (i+1) - node i) * (height i + height (i+1)) / 2

private def total : ℕ → ℚ
  | 0 => 0
  | i+1 => total i + area i

private theorem total_lt : total 24 < 1 := by
  decide +kernel

private def denom (x : ℝ) := 344/1000 + x - x * log x
private def speedInv (x : ℝ) := (denom x)⁻¹

private lemma denom_pos {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 < denom x := by
  unfold denom
  linarith [hx.1, mul_nonpos_of_nonneg_of_nonpos hx.1 (log_nonpos hx.1 hx.2)]

private lemma cont : ContinuousOn speedInv (Icc 0 1) := by
  have h : Continuous denom := (continuous_const.add continuous_id).sub continuous_mul_log
  exact h.continuousOn.inv₀ (fun _ hx ↦ (denom_pos hx).ne')

private lemma denom_le {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (p : ℝ) :
    denom x ≤ 344/1000 + exp (-p) + p*x := by
  unfold denom
  rcases hx.1.eq_or_lt with h | h
  · subst x
    simpa using (exp_pos (-p)).le
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (-p - log x)) h.le
  rw [exp_sub, exp_log h, div_mul_cancel₀ _ h.ne'] at he
  linarith

private lemma convex_inv {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    (a*u+b*v)⁻¹ ≤ a*u⁻¹ + b*v⁻¹ := by
  have hp : 0 < a*u+b*v := by
    rcases ha.eq_or_lt with h|h
    · rw [← h, zero_mul, zero_add]
      exact mul_pos (by linarith) hv
    exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg hb hv.le)
  field_simp
  nlinarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u-v)),
    congrArg (fun z : ℝ ↦ z^2 * u*v) hab]

private lemma convex_speed : ConvexOn ℝ (Icc 0 1) speedInv := by
  refine ⟨convex_Icc .., ?_⟩
  intro x hx y hy a b ha hb hab
  have hc := convexOn_mul_log.2 (show x ∈ Ici (0:ℝ) from hx.1)
    (show y ∈ Ici (0:ℝ) from hy.1) ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  refine le_trans ?_ (convex_inv (denom_pos hx) (denom_pos hy) ha hb hab)
  apply inv_anti₀
  · rcases ha.eq_or_lt with h|h
    · rw [← h, zero_mul, zero_add]
      exact mul_pos (by linarith) (denom_pos hy)
    exact add_pos_of_pos_of_nonneg (mul_pos h (denom_pos hx)) (mul_nonneg hb (denom_pos hy).le)
  unfold denom
  linarith

private def tilt (x : ℝ) := (1-x)/(1+x)
private def error (x : ℝ) := -3*log x - 6*(tilt x + (tilt x)^3/3)

private lemma error_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt error (-3*(1-x)^4/(x*(1+x)^4)) x := by
  have hp : 0 < 1+x := by positivity
  have h := hasDerivAt_id' x
  have ht := ((h.const_sub 1).div (h.const_add 1) hp.ne')
  have hd := ((h.log hx.ne').const_mul (-3)).sub
    ((ht.add ((ht.pow 3).div_const 3)).const_mul 6)
  convert hd using 1
  · rfl
  norm_num [Pi.div_apply]
  field_simp
  ring

private lemma error_nonneg {x : ℝ} (hx : 0 < x) (hle : x ≤ 1) : 0 ≤ error x := by
  have h : AntitoneOn error (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun z hz ↦ (error_deriv hz).continuousAt.continuousWithinAt
    · exact fun z hz ↦ (error_deriv (interior_subset hz)).differentiableAt.differentiableWithinAt
    intro z hz
    have hz' : 0 < z := interior_subset hz
    rw [(error_deriv hz').deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) (by positivity)
  have he := h hx (show (1:ℝ) ∈ Ioi 0 by norm_num) hle
  simpa [show error 1 = 0 by norm_num [error, tilt]] using he

private lemma node_mem {i : ℕ} (hi : i ≤ 24) : (node i : ℝ) ∈ Icc (0:ℝ) 1 := by
  unfold node
  push_cast
  have h : (i:ℝ) ≤ 24 := by exact_mod_cast hi
  exact ⟨by positivity, pow_le_one₀ (by positivity) (by linarith)⟩

private lemma height_le {i : ℕ} (hi : i ≤ 24) :
    speedInv (node i) ≤ (height i : ℝ) := by
  unfold speedInv denom node height
  simp only [node]
  push_cast
  rcases Nat.eq_zero_or_pos i with rfl|hp
  · norm_num
  have hz : 0 < (i:ℝ)/24 := by positivity
  have hle : (i:ℝ) ≤ 24 := by exact_mod_cast hi
  have ht : 0 ≤ (24-(i:ℝ))/(24+i) := div_nonneg (by linarith) (by positivity)
  apply inv_anti₀ (by positivity)
  have he := error_nonneg hz (by linarith)
  unfold error at he
  rw [show tilt ((i:ℝ)/24) = (24-i)/(24+i) by unfold tilt; field_simp] at he
  rw [log_pow]
  push_cast
  linarith only [mul_nonneg (pow_nonneg hz.le 3) he]

private lemma segment {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hab : a < b) :
    (∫ x in a..b, speedInv x) ≤ (b-a)*(speedInv a + speedInv b)/2 := by
  let c := (speedInv b - speedInv a)/(b-a)
  have h₁ : IntervalIntegrable (fun x ↦ speedInv a) volume a b :=
    intervalIntegrable_const
  have h₂ : IntervalIntegrable (fun x ↦ (x-a)*c) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h₀ := cont.mono (Icc_subset_Icc ha.1 hb.2)
  calc
    _ ≤ ∫ x in a..b, speedInv a + (x-a)*c := by
      refine intervalIntegral.integral_mono_on hab.le
        (h₀.intervalIntegrable_of_Icc hab.le) (h₁.add h₂) ?_
      intro x hx
      rcases hx.1.eq_or_lt with rfl|h
      · simp
      have hx' := Icc_subset_Icc ha.1 hb.2 hx
      have hm := convex_speed.secant_mono ha hx' hb h.ne' hab.ne' hx.2
      have he : speedInv x - speedInv a ≤ c*(x-a) := (div_le_iff₀ (sub_pos.mpr h)).mp hm
      linarith
    _ = _ := by
      rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const,
        intervalIntegral.integral_mul_const,
        intervalIntegral.integral_sub (continuous_id'.intervalIntegrable a b)
          intervalIntegrable_const,
        integral_id, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
      unfold c
      have hd := sub_pos.mpr hab
      field_simp
      ring

private lemma partial_bound (i : ℕ) (hi : i ≤ 24) :
    (∫ x in (0:ℝ)..(node i : ℝ), speedInv x) ≤ total i := by
  induction i with
  | zero => norm_num [node, total]
  | succ i ih =>
    have hi' := Nat.le_of_succ_le hi
    have ha := node_mem hi'
    have hb := node_mem hi
    have hab : (node i : ℝ) < node (i+1) := by
      unfold node
      push_cast
      gcongr
      linarith
    have h₀ := (cont.mono (Icc_subset_Icc le_rfl ha.2)).intervalIntegrable_of_Icc
      (μ := volume) ha.1
    have h₁ := (cont.mono (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc
      (μ := volume) hab.le
    rw [← intervalIntegral.integral_add_adjacent_intervals h₀ h₁, total, Rat.cast_add]
    refine add_le_add (ih hi') ((segment ha hb hab).trans ?_)
    unfold area
    push_cast
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (height_le hi') (height_le hi)) (sub_nonneg.mpr hab.le)) (by norm_num)

private lemma integral_lt : (∫ x in (0:ℝ)..1, speedInv x) < 1 := by
  have h := (partial_bound 24 le_rfl).trans_lt
    (show (total 24 : ℝ) < 1 by exact_mod_cast total_lt)
  rwa [show (node 24 : ℝ) = 1 by norm_num [node]] at h

end Clock

/-- A single continuous reciprocal upper bound for every nonnegative tail rate. -/
theorem stream_clock : ∃ b : ℝ → ℝ, ContinuousOn b (Icc 0 1) ∧
    (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ b x ∧ ∀ p : ℝ, 0 ≤ p →
      1 ≤ b x * (344/1000 + exp (-p) + p*x)) ∧ (∫ x in (0:ℝ)..1, b x) < 1 := by
  refine ⟨Clock.speedInv, Clock.cont, ?_, Clock.integral_lt⟩
  intro x hx
  exact ⟨(inv_pos.mpr (Clock.denom_pos hx)).le, fun p _ ↦
    (one_le_inv_mul₀ (Clock.denom_pos hx)).mpr (Clock.denom_le hx p)⟩

end ProphetSeparation.WidthBarrier

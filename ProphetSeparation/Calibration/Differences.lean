module

public import ProphetSeparation.Calibration.Primitive
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact differences of reciprocal-power integrals

For each exponent the divided difference is polynomial in the
two reciprocals. Integrate this polynomial over the new interval,
leaving a single ordinary divided difference at the moving endpoint.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration.Drift

open Set

open intervalIntegral

variable (D : Drift) {p a w L z : ℝ}

open Filter
open scoped Topology

/-- The quotient of the drop in reciprocal powers by the rise in the denominator. -/
def lag : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | m + 1, x, y => x * (y ^ (m + 1) + lag m x y)

/-- Integrated divided difference, with old and new parameters p,a and q,b. -/
def exchange (p a q b : ℝ) (f : ℝ → ℝ) (m : ℕ) (X : ℝ) :=
  ∫ z in (0 : ℝ)..X, f z * lag m (D.level p a z)⁻¹ (D.level q b z)⁻¹

variable {f : ℝ → ℝ} {q b : ℝ}

theorem lag_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (m : ℕ) :
    (y - x) * lag m x⁻¹ y⁻¹ = (x⁻¹) ^ m - (y⁻¹) ^ m := by
  induction m with
  | zero => simp [lag]
  | succ m ih =>
    rw [lag, mul_left_comm, mul_add, ih, pow_succ, pow_succ]
    field_simp
    ring

theorem lag_cont {x y : ℝ → ℝ} (hx : Continuous x) (hy : Continuous y) (m : ℕ) :
    Continuous (fun z ↦ lag m (x z) (y z)) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih => exact hx.mul ((hy.pow (m+1)).add ih)

theorem power_deriv (hp : 0 ≤ p) (ha : 0 < a) (hf : Continuous f) (m : ℕ) (L : ℝ) :
    HasDerivAt (D.power p a f m) (f L * ((D.level p a L)⁻¹) ^ m) L :=
  areaTo_deriv (hf.mul ((D.inv_cont hp ha).pow m)) L

theorem exchange_succ (hp : 0 ≤ p) (ha : 0 < a) (hq : 0 ≤ q) (hb : 0 < b)
    (hf : Continuous f) (m : ℕ) (X : ℝ) :
    let g := fun z ↦ f z * (D.level p a z)⁻¹
    D.exchange p a q b f (m+1) X =
      D.power q b g (m+1) X + D.exchange p a q b g m X := by
  intro g
  have hg : Continuous g := hf.mul (D.inv_cont hp ha)
  have ht := lag_cont (D.inv_cont hp ha) (D.inv_cont hq hb) m
  unfold power exchange
  rw [← integral_add (f := fun z ↦ g z * ((D.level q b z)⁻¹) ^ (m+1))
    (g := fun z ↦ g z * lag m (D.level p a z)⁻¹ (D.level q b z)⁻¹)
    ((hg.mul ((D.inv_cont hq hb).pow _)).intervalIntegrable _ _)
    ((hg.mul ht).intervalIntegrable _ _)]
  apply integral_congr
  intro z _
  simp only [lag, g]
  ring

theorem tendsto_exchange {ι : Type*} {l : Filter ι} {Q B X : ι → ℝ}
    (hp : 0 ≤ p) (ha : 0 < a) (hQ : Tendsto Q l (𝓝 p)) (hB : Tendsto B l (𝓝 a))
    (hX : Tendsto X l (𝓝 L)) (hQ' : ∀ᶠ i in l, 0 ≤ Q i) (hf : Continuous f) (m : ℕ) :
    Tendsto (fun i ↦ D.exchange p a (Q i) (B i) f m (X i)) l
      (𝓝 (m * D.power p a f (m+1) L)) := by
  induction m generalizing f with
  | zero =>
    simpa [exchange, lag] using (tendsto_const_nhds (x := (0 : ℝ)) (f := l))
  | succ m ih =>
    let g := fun z ↦ f z * (D.level p a z)⁻¹
    have hg : Continuous g := hf.mul (D.inv_cont hp ha)
    have he : D.power p a g (m+1) L = D.power p a f (m+1+1) L := by
      apply integral_congr
      intro z _
      simp only [g, pow_succ]
      ring
    have ht := (D.tendsto_power hp ha hQ hB hX hQ' hg (m+1)).add (ih hg)
    rw [Nat.cast_succ, ← he, add_comm (m : ℝ) 1, add_mul, one_mul]
    apply ht.congr'
    filter_upwards [hQ', hB.eventually (lt_mem_nhds ha)] with i hi hi'
    exact (D.exchange_succ hp ha hi hi' hf m _).symm

theorem power_parameter (hp : 0 ≤ p) (ha : 0 < a) (hq : 0 ≤ q) (hb : 0 < b)
    (hf : Continuous f) (m : ℕ) (X : ℝ) :
    D.power p a f m X - D.power q b f m X =
      (b - a) * D.exchange p a q b f m X +
        (q - p) * D.exchange p a q b (fun z ↦ f z * D.T z) m X := by
  let k := fun z ↦ lag m (D.level p a z)⁻¹ (D.level q b z)⁻¹
  have hk : Continuous k := lag_cont (D.inv_cont hp ha) (D.inv_cont hq hb) m
  unfold power exchange
  rw [← integral_sub (f := fun z ↦ f z * ((D.level p a z)⁻¹) ^ m)
    (g := fun z ↦ f z * ((D.level q b z)⁻¹) ^ m)
    ((hf.mul ((D.inv_cont hp ha).pow m)).intervalIntegrable _ _)
    ((hf.mul ((D.inv_cont hq hb).pow m)).intervalIntegrable _ _),
    ← integral_const_mul, ← integral_const_mul (q - p)]
  rw [← integral_add (f := fun z ↦ (b - a) * (f z * k z))
    (g := fun z ↦ (q - p) * (f z * D.T z * k z))
    (((hf.mul hk).intervalIntegrable _ _).const_mul _)
    ((((hf.mul D.T_cont).mul hk).intervalIntegrable _ _).const_mul _)]
  apply integral_congr
  intro z _
  dsimp only [k]
  rw [← mul_sub, ← lag_mul (D.level_pos hp ha z) (D.level_pos hq hb z)]
  unfold level
  ring

theorem power_difference (hp : 0 ≤ p) (ha : 0 < a) (hq : 0 ≤ q) (hb : 0 < b)
    (hf : Continuous f) (m : ℕ) (L X : ℝ) :
    D.power q b f m X - D.power p a f m L =
      (X - L) * dslope (D.power p a f m) L X -
        (b - a) * D.exchange p a q b f m X -
        (q - p) * D.exchange p a q b (fun z ↦ f z * D.T z) m X := by
  rw [← smul_eq_mul, sub_smul_dslope]
  linarith only [D.power_parameter hp ha hq hb hf m X]

theorem power_one (p a : ℝ) : D.power p a (fun _ ↦ 1) 1 = D.run p a := by
  ext x
  simp [power, run]

theorem run_difference (hp : 0 ≤ p) (ha : 0 < a) (hq : 0 ≤ q) (hb : 0 < b) (L X : ℝ) :
    D.run q b X - D.run p a L =
      (X - L) * dslope (D.run p a) L X -
        (b - a) * D.exchange p a q b (fun _ ↦ 1) 1 X -
        (q - p) * D.exchange p a q b D.T 1 X := by
  simpa only [D.power_one, one_mul] using
    D.power_difference hp ha hq hb (continuous_const (y := (1 : ℝ))) 1 L X

end ProphetSeparation.Calibration.Drift

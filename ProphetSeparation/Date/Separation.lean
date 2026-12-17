module

public import ProphetSeparation.Date.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous credits from support inequalities

If every nonnegative price is met separately, a single finite mixture
meets all slightly reduced targets at once. Separate the open set of
strict improvements at positive targets. This avoids closing the hull
or needing positivity of null types.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Date

open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

/-- A finite probability distribution. -/
structure Mix (α : Type) where
  idx : Type
  [finite : Fintype idx]
  weight : idx → ℝ
  nn : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1
  val : idx → α

attribute [instance] Mix.finite

variable {α ι : Type} [Fintype ι]

/-- Expectation over the seed chosen before play. -/
def Mix.avg (m : Mix α) (f : α → ℝ) := ∑ i, m.weight i * f (m.val i)

theorem Mix.avg_mono (m : Mix α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    m.avg f ≤ m.avg g := by
  exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h _) (m.nn i)

theorem Mix.avg_const (m : Mix α) (x : ℝ) : m.avg (fun _ ↦ x) = x := by
  rw [avg, ← sum_mul, m.total, one_mul]

theorem Mix.avg_nn (m : Mix α) {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ m.avg f := by
  exact sum_nonneg fun i _ ↦ mul_nonneg (m.nn i) (h _)

theorem Mix.avg_mul (m : Mix α) (r : ℝ) (f : α → ℝ) :
    m.avg (fun a ↦ r * f a) = r * m.avg f := by
  rw [avg, avg, mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

private theorem separate (x : α → ι → ℝ) (t : ι → ℝ) {b d : ℝ} (hbd : b < d)
    (hp : ∀ p : ι → ℝ, (∀ i, 0 ≤ p i) →
      ∃ a, d * (∑ i, p i * t i) ≤ ∑ i, p i * x a i) :
    ∃ z ∈ convexHull ℝ (Set.range x), ∀ i, 0 < t i → b * t i < z i := by
  classical
  by_contra h
  let U := {z : ι → ℝ | ∀ i, 0 < t i → b * t i < z i}
  have hopen : IsOpen U := by
    have he : U = ⋂ i : {i // 0 < t i}, {z : ι → ℝ | b * t i < z i} := by
      ext z
      simp [U]
    rw [he]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i.val)
  have hc : Convex ℝ U := by
    intro u hu v hv r s hr hs hsum i hi
    have hh := convex_halfSpace_gt (LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).isLinear
      (b * t i)
    exact hh (hu i hi) (hv i hi) hr hs hsum
  have hd : Disjoint U (convexHull ℝ (Set.range x)) :=
    Set.disjoint_left.mpr fun z hz hz' ↦ h ⟨z, hz', hz⟩
  obtain ⟨L, r, hl, hr⟩ := geometric_hahn_banach_open hc hopen (convex_convexHull ℝ _) hd
  let e (i : ι) (j : ι) := if i = j then (1 : ℝ) else 0
  have hdt : d • t ∈ U := fun i hi ↦ mul_lt_mul_of_pos_right hbd hi
  have hh := hl _ hdt
  let p (i : ι) := - L (e i)
  have hpos (i) : 0 ≤ p i := by
    apply neg_nonneg.mpr
    by_contra! h'
    let k := (r - L (d • t)) / L (e i)
    have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr hh.le) h'.le
    have hu : d • t + k • e i ∈ U := by
      intro j hj
      refine (hdt j hj).trans_le (le_add_of_nonneg_right ?_)
      exact mul_nonneg hk (by unfold e; split <;> norm_num)
    have hu' := hl _ hu
    rw [map_add, map_smul L k, smul_eq_mul, show k * L (e i) = r - L (d • t) from
      div_mul_cancel₀ _ h'.ne'] at hu'
    linarith
  have repr (v : ι → ℝ) : (∑ i, p i * v i) = - L v := by
    have he : ∑ i, v i • e i = v := by
      ext j
      simp [e]
    calc
      _ = - L (∑ i, v i • e i) := by
        simp only [p, map_sum, map_smul, smul_eq_mul, ← sum_neg_distrib]
        exact sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [he]
  obtain ⟨a, ha⟩ := hp p hpos
  rw [repr, repr] at ha
  rw [map_smul, smul_eq_mul] at hh
  linarith [hr (x a) (subset_convexHull ℝ _ (Set.mem_range_self a))]

theorem simultaneous (x : α → ι → ℝ) (t : ι → ℝ) {b d : ℝ} (hbd : b < d) (hb : 0 ≤ b)
    (hx : ∀ a i, 0 ≤ x a i)
    (hp : ∀ p : ι → ℝ, (∀ i, 0 ≤ p i) →
      ∃ a, d * (∑ i, p i * t i) ≤ ∑ i, p i * x a i) :
    ∃ m : Mix α, ∀ i, b * t i ≤ m.avg (fun a ↦ x a i) := by
  obtain ⟨z, hz, h⟩ := separate x t hbd hp
  obtain ⟨K, hK, w, v, hw, ht, hv, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hz
  choose a ha using hv
  let m : Mix α := ⟨K, w, hw, ht, a⟩
  refine ⟨m, fun i ↦ ?_⟩
  rcases le_or_gt (t i) 0 with hi | hi
  · exact (mul_nonpos_of_nonneg_of_nonpos hb hi).trans (m.avg_nn fun u ↦ hx u i)
  have hh := h i hi
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← ha] at hh
  exact hh.le

end ProphetSeparation.Date

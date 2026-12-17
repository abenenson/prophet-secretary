module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A chain estimate from the subset constraints

The reduction in Chen, Huang, Li and Tang, SODA 2025, Appendix B uses the
logarithms of the probabilities of missing an item. Here the supporting slopes
are chosen first. Inductively remove a label of largest remaining slope, keeping
the product of the preceding miss probabilities. Once the slope reaches zero,
no strict positivity of that product is needed.
-/

public noncomputable section

namespace ProphetSeparation
namespace Chain

open Finset

/-- The local data for one label. A zero slope covers the saturated case,
including an identity which always triggers. -/
structure Support (f : ℝ → ℝ) (b q y p : ℝ) : Prop where
  mass : 0 ≤ b
  miss : 0 ≤ q
  slope : 0 ≤ p
  positive : 0 < p → 0 < q
  flat : p = 0 → ∀ m, b ≤ m → m ≤ 1 → f m - f (m - b) ≤ y
  tangent : 0 < p → ∀ m, b < m → m ≤ 1 →
    f m - f (m - b) - y ≤ p * (Real.log m - Real.log (m - b) + Real.log q)

variable {ι : Type} [DecidableEq ι] {f : ℝ → ℝ} {b q y p : ι → ℝ}

/-- Subset constraints with the already processed prefix absorbed into `m` and `P`. -/
def Feasible (b q : ι → ℝ) (S : Finset ι) (m P : ℝ) : Prop :=
  ∀ J ⊆ S, P * ∏ i ∈ J, q i ≤ m - ∑ i ∈ J, b i

omit [DecidableEq ι] in
theorem Feasible.le {S : Finset ι} {m P : ℝ} (h : Feasible b q S m P) : P ≤ m := by
  simpa using h ∅ (empty_subset _)

theorem Feasible.erase {S : Finset ι} {m P : ℝ} (h : Feasible b q S m P) {i : ι}
    (hi : i ∈ S) : Feasible b q (S.erase i) (m - b i) (P * q i) := by
  intro J hJ
  have hn : i ∉ J := notMem_mono hJ (notMem_erase i S)
  have he := h (insert i J) (insert_subset_iff.mpr ⟨hi, hJ.trans (erase_subset _ _)⟩)
  rw [prod_insert hn, sum_insert hn, ← mul_assoc, ← sub_sub] at he
  exact he

private theorem log_budget {m P L p : ℝ} (hm : P ≤ m) (hp : 0 ≤ p) (hL : p ≤ L)
    (hP : 0 < L → 0 < P) : p * (Real.log m - Real.log P) ≤ L * (Real.log m - Real.log P) := by
  rcases (hp.trans hL).eq_or_lt with he | hl
  · rw [show p = L from le_antisymm hL (he.symm.trans_le hp)]
  · exact mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr (Real.log_le_log (hP hl) hm))

private theorem step {b q y p m P : ℝ} (h : Support f b q y p)
    (hP : 0 ≤ P) (hpos : 0 < p → 0 < P) (hu : m ≤ 1) (hle : P * q ≤ m - b) :
    f m - f (m - b) - y ≤
      p * (Real.log m - Real.log P) - p * (Real.log (m - b) - Real.log (P * q)) := by
  rcases h.slope.eq_or_lt with he | hp
  · have hb := sub_nonneg.mp ((mul_nonneg hP h.miss).trans hle)
    rw [← he, zero_mul, zero_mul, sub_zero]
    exact sub_nonpos.mpr (h.flat he.symm m hb hu)
  · have hb := sub_pos.mp ((mul_pos (hpos hp) (h.positive hp)).trans_le hle)
    rw [Real.log_mul (hpos hp).ne' (h.positive hp).ne']
    exact (h.tangent hp m hb hu).trans_eq (by ring)

private theorem bound (hf : ∀ m, 0 ≤ m → m ≤ 1 → f m ≤ m)
    (hs : ∀ i, Support f (b i) (q i) (y i) (p i))
    (S : Finset ι) (m P L : ℝ) (hu : m ≤ 1) (hP : 0 ≤ P) (hL : 0 ≤ L)
    (hpos : 0 < L → 0 < P) (hb : ∀ i ∈ S, p i ≤ L) (h : Feasible b q S m P) :
    f m ≤ m - ∑ i ∈ S, b i + ∑ i ∈ S, y i + L * (Real.log m - Real.log P) := by
  induction S using Finset.strongInductionOn generalizing m P L with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · have hl := log_budget h.le (le_refl 0) hL hpos
      rw [zero_mul] at hl
      rw [sum_empty, sum_empty, sub_zero, add_zero]
      exact (hf m (hP.trans h.le) hu).trans (le_add_of_nonneg_right hl)
    obtain ⟨i, hi, hmax⟩ := S.exists_max_image p hne
    have hs' := hs i
    have hp : 0 < p i → 0 < P := fun hpi ↦ hpos (hpi.trans_le (hb i hi))
    have he := h.erase hi
    have hr := ih (S.erase i) (erase_ssubset hi) (m - b i) (P * q i) (p i)
      ((sub_le_self m hs'.mass).trans hu) (mul_nonneg hP hs'.miss) hs'.slope
      (fun hpi ↦ mul_pos (hp hpi) (hs'.positive hpi))
      (fun j hj ↦ hmax j (mem_of_mem_erase hj)) he
    have hstep := step hs' hP hp hu he.le
    have hlog := log_budget h.le hs'.slope (hb i hi) hpos
    rw [← add_sum_erase S b hi, ← add_sum_erase S y hi]
    linarith only [hr, hstep, hlog]

/-- Total credit plus leftover mass covers the endpoint of the potential. -/
theorem endpoint [Fintype ι] (hf : ∀ m, 0 ≤ m → m ≤ 1 → f m ≤ m)
    (hs : ∀ i, Support f (b i) (q i) (y i) (p i))
    (h : ∀ J : Finset ι, ∑ i ∈ J, b i ≤ 1 - ∏ i ∈ J, q i) :
    f 1 ≤ 1 - ∑ i, b i + ∑ i, y i := by
  have he : Feasible b q univ 1 1 := by
    intro J _
    rw [one_mul]
    exact le_sub_comm.mp (h J)
  have hb : ∀ i ∈ univ, p i ≤ ∑ j, p j :=
    fun i hi ↦ single_le_sum (fun j _ ↦ (hs j).slope) hi
  simpa using bound hf hs univ 1 1 (∑ i, p i) le_rfl zero_le_one
    (sum_nonneg fun i _ ↦ (hs i).slope) (fun _ ↦ zero_lt_one) hb he


/-- A local constraint and its first two derivatives. The final test gives convexity
of the negative logarithm of the slack, only where that slack is positive. -/
structure Shape (h a : ℝ) (ψ d e : ℝ → ℝ) : Prop where
  first : ∀ x ∈ Set.Icc 0 a, HasDerivAt ψ (d x) x
  second : ∀ x ∈ Set.Icc 0 a, HasDerivAt d (e x) x
  pos : ∀ x ∈ Set.Icc 0 a, 0 < d x
  test : ∀ x ∈ Set.Icc 0 a, ψ x < h → 0 ≤ d x ^ 2 + e x * (h - ψ x)

variable {h a : ℝ} {ψ d e : ℝ → ℝ}

theorem Shape.increasing (s : Shape h a ψ d e) : StrictMonoOn ψ (Set.Icc 0 a) := by
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (fun x hx ↦ (s.first x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (s.first x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ s.pos x (interior_subset hx))

private theorem tangent_lower {F : ℝ → ℝ} {D : Set ℝ} {x y r : ℝ}
    (hc : ConvexOn ℝ D F) (hx : x ∈ D) (hy : y ∈ D) (hd : HasDerivAt F r x) :
    r * (y - x) ≤ F y - F x := by
  rcases lt_trichotomy x y with h | rfl | h
  · have he := hc.le_slope_of_hasDerivAt hx hy h hd
    rw [slope_def_field] at he
    exact (le_div_iff₀ (sub_pos.mpr h)).mp he
  · simp
  · have he := hc.slope_le_of_hasDerivAt hy hx h hd
    rw [slope_def_field] at he
    linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp he]

/-- Supporting slope with no need to construct an inverse or take a logarithm at zero. -/
theorem Shape.tangent (s : Shape h a ψ d e) {y z : ℝ}
    (hy : y ∈ Set.Icc 0 a) (hz : z ∈ Set.Icc 0 a) (hY : ψ y < h) (hZ : ψ z < h) :
    z - y ≤ (h - ψ y) / d y * (Real.log (h - ψ y) - Real.log (h - ψ z)) := by
  let D := Set.Icc (0 : ℝ) (max y z)
  have hD : D ⊆ Set.Icc 0 a := Set.Icc_subset_Icc le_rfl (max_le hy.2 hz.2)
  have slack (x : ℝ) (hx : x ∈ D) : 0 < h - ψ x := by
    apply sub_pos.mpr
    rcases le_max_iff.mp hx.2 with hxy | hxz
    · exact (s.increasing.monotoneOn (hD hx) hy hxy).trans_lt hY
    · exact (s.increasing.monotoneOn (hD hx) hz hxz).trans_lt hZ
  let F (x : ℝ) := -Real.log (h - ψ x)
  let G (x : ℝ) := d x / (h - ψ x)
  have hd (x : ℝ) (hx : x ∈ D) : HasDerivAt F (G x) x := by
    have he := (((s.first x (hD hx)).const_sub h).log (slack x hx).ne').fun_neg
    simpa only [neg_div, neg_neg, F, G] using he
  have he (x : ℝ) (hx : x ∈ D) :
      HasDerivAt G ((e x * (h - ψ x) - d x * -d x) / (h - ψ x) ^ 2) x :=
    (s.second x (hD hx)).div ((s.first x (hD hx)).const_sub h) (slack x hx).ne'
  have hf : ConvexOn ℝ D F := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ (he x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    apply div_nonneg _ (sq_nonneg _)
    have hx' : x ∈ D := interior_subset hx
    linarith only [s.test x (hD hx') (sub_pos.mp (slack x hx'))]
  have hy' : y ∈ D := ⟨hy.1, le_max_left _ _⟩
  have hz' : z ∈ D := ⟨hz.1, le_max_right _ _⟩
  have h1 := tangent_lower hf hy' hz' (hd y hy')
  dsimp only [F, G] at h1
  rw [neg_sub_neg] at h1
  have hp := s.pos y hy
  have hq := slack y hy'
  field_simp at h1 ⊢
  linarith only [h1]


/-- An increasing potential with increments controlled on every subinterval. -/
structure Potential (h H : ℝ) (φ : ℝ → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  zero : f 0 = 0
  last : f 1 ≤ H
  inc : ∀ l m, 0 ≤ l → l ≤ m → m ≤ 1 → f m - f l ∈ Set.Icc 0 (m - l)
  pair : ∀ l m, 0 ≤ l → l ≤ m → m ≤ 1 → m * φ (m - l) (f m - f l) ≤ h * (m - l)

variable {φ : ℝ → ℝ → ℝ} {H : ℝ}

theorem Potential.le (hf : Potential h H φ f) (m : ℝ) (hm : 0 ≤ m) (hu : m ≤ 1) :
    f m ≤ m := by
  simpa only [hf.zero, sub_zero] using (hf.inc 0 m le_rfl hm hu).2

theorem Potential.increment (hf : Potential h H φ f) {b m : ℝ} (hb : 0 ≤ b)
    (hl : b ≤ m) (hu : m ≤ 1) :
    f m - f (m - b) ∈ Set.Icc 0 (min b H) ∧
      m * φ b (f m - f (m - b)) ≤ h * b := by
  have h0 := sub_nonneg.mpr hl
  have hm := sub_le_self m hb
  have h1 := hf.inc (m - b) m h0 hm hu
  have h2 := hf.pair (m - b) m h0 hm hu
  rw [sub_sub_cancel] at h1 h2
  refine ⟨⟨h1.1, le_min h1.2 ?_⟩, h2⟩
  have h3 := (hf.inc 0 (m - b) le_rfl h0 (hm.trans hu)).1
  have h4 := (hf.inc m 1 (hb.trans hl) hu le_rfl).1
  linarith only [h3, h4, hf.zero, hf.last]

private theorem log_compare {a z q b m : ℝ} (hh : 0 < h) (hbm : b < m)
    (hm : 0 < m) (ha : a < h) (hu : h * (1 - q) ≤ a) (hz : m * z ≤ h * b) :
    z < h ∧ Real.log (h - a) - Real.log (h - z) ≤
      Real.log m - Real.log (m - b) + Real.log q := by
  have hq : 0 < q := by
    apply lt_of_mul_lt_mul_left _ hh.le
    linarith
  have hZ : z < h := by
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith only [hz, mul_lt_mul_of_pos_left hbm hh]
  refine ⟨hZ, ?_⟩
  have h1 := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hbm.le)
  have h2 := mul_le_mul_of_nonneg_right hz hq.le
  have hh' : (h - a) * (m - b) ≤ (h - z) * m * q := by linarith only [h1, h2]
  have hl := Real.log_le_log (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hbm)) hh'
  rw [Real.log_mul (sub_pos.mpr ha).ne' (sub_pos.mpr hbm).ne',
    Real.log_mul (mul_pos (sub_pos.mpr hZ) hm).ne' hq.ne',
    Real.log_mul (sub_pos.mpr hZ).ne' hm.ne'] at hl
  linarith only [hl]

/-- Construct a support for one label. If the available credit already reaches the
cap, the flat case suffices without any condition on the value of the shape there. -/
theorem support_exists (hh : 0 < h) (hf : Potential h H φ f)
    {b q y : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hy : 0 ≤ y)
    (hs : Shape h (min b H) (φ b) d e)
    (he : y < min b H → h * (1 - q) ≤ φ b y) :
    ∃ p, Support f b q y p := by
  by_cases hcap : y < min b H
  · have hy' : y ∈ Set.Icc 0 (min b H) := ⟨hy, hcap.le⟩
    by_cases ha : φ b y < h
    · have hpos : 0 < q := by
        apply lt_of_mul_lt_mul_left _ hh.le
        linarith only [he hcap, ha]
      have hp := div_pos (sub_pos.mpr ha) (hs.pos y hy')
      refine ⟨_, hb, hq, hp.le, fun _ ↦ hpos, fun h0 ↦ (hp.ne' h0).elim, ?_⟩
      intro _ m hl hu
      obtain ⟨hz, he'⟩ := hf.increment hb hl.le hu
      obtain ⟨hZ, hlog⟩ := log_compare hh hl (hb.trans_lt hl) ha (he hcap) he'
      exact (hs.tangent hy' hz ha hZ).trans (mul_le_mul_of_nonneg_left hlog hp.le)
    · refine ⟨0, hb, hq, le_rfl, by simp, ?_, by simp⟩
      intro _ m hl hu
      obtain ⟨hz, he'⟩ := hf.increment hb hl hu
      apply (hs.increasing.le_iff_le hz hy').mp
      have hm := (hy.trans_lt (lt_of_lt_of_le hcap (min_le_left _ _))).trans_le hl
      apply le_of_mul_le_mul_left _ hm
      exact he'.trans (by rw [mul_comm h]; exact mul_le_mul hl (le_of_not_gt ha) hh.le hm.le)
  · refine ⟨0, hb, hq, le_rfl, by simp, ?_, by simp⟩
    exact fun _ m hl hu ↦ (hf.increment hb hl hu).1.2.trans (le_of_not_gt hcap)

/-- Partition reduction with arbitrary shapes. -/
theorem partition [Fintype ι] (hh : 0 < h) (hf : Potential h H φ f)
    (hb : ∀ i, 0 ≤ b i) (hq : ∀ i, 0 ≤ q i) (hy : ∀ i, 0 ≤ y i)
    (hs : ∀ i, ∃ d e, Shape h (min (b i) H) (φ (b i)) d e)
    (he : ∀ i, y i < min (b i) H → h * (1 - q i) ≤ φ (b i) (y i))
    (hB : ∀ J : Finset ι, ∑ i ∈ J, b i ≤ 1 - ∏ i ∈ J, q i) :
    f 1 ≤ 1 - ∑ i, b i + ∑ i, y i := by
  have ht (i : ι) : ∃ p, Support f (b i) (q i) (y i) p := by
    obtain ⟨_, _, hi⟩ := hs i
    exact support_exists hh hf (hb i) (hq i) (hy i) hi (he i)
  exact endpoint hf.le (fun i ↦ (ht i).choose_spec) hB

end Chain

end ProphetSeparation

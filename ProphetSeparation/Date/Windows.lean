module

public import ProphetSeparation.Date.Position
public import ProphetSeparation.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clock certificates as first-eligible rules

`windows_select` reverses the time coordinate. `table_of_clock` uses the
same fixed point as the adaptive lower bound and removes the date seed.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Date

open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n)

/-- A rule that changes tables at a fixed date. The new table is used at
the switching point itself. -/
def switch (t : ℝ) (a b : Rule n) : Rule n := by
  exact {
    accept := fun i v u ↦ if u < t then a.accept i v u else b.accept i v u
    bounds := by
      intro i v u
      split
      · exact a.bounds i v u
      · exact b.bounds i v u
    measurable := fun i v ↦ Measurable.ite measurableSet_Iio (a.measurable i v)
      (b.measurable i v)
    right := by
      intro i v u
      by_cases h : u < t
      · refine (a.right i v u).congr_of_eventuallyEq ?_ (ite_eq_left h)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with x hx
        exact ite_eq_left hx
      · refine (b.right i v u).congr_of_eventuallyEq ?_ (ite_eq_right h)
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact ite_eq_right (not_lt.mpr ((le_of_not_gt h).trans hx))
  }

/-- Constant fractional decisions, including the deterministic extremes. -/
def fixed (f : Fin n → ℝ → ℝ) (hf : ∀ i v, f i v ∈ Icc (0 : ℝ) 1) : Rule n := by
  exact {
    accept := fun i v _ ↦ f i v
    bounds := fun i v _ ↦ hf i v
    measurable := fun _ _ ↦ measurable_const
    right := fun _ _ _ ↦ continuousWithinAt_const
  }

/-- Accept starting at a type-specific date. -/
def windows (x : Fin n → ℝ → ℝ) : Rule n := by
  exact {
    accept := fun i v t ↦ if t < 1 - x i v then 0 else 1
    bounds := by intro i v t; split <;> simp
    measurable := fun i v ↦ Measurable.ite measurableSet_Iio measurable_const measurable_const
    right := fun i v t ↦
      (switch (1 - x i v) (fixed (n := n) (fun _ _ ↦ 0) (by simp))
        (fixed (fun _ _ ↦ 1) (by simp))).right i v t
  }

variable (x : Fin n → ℝ → ℝ)

/-- Survival in elapsed time equals the original clock survival in remaining time. -/
theorem windows_survive (hx : ∀ i v, x i v ≤ 1)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    survive I (windows x) i t = Clock.survival I x i (1 - t) := by
  unfold survive Clock.survival
  apply congrArg ((1 : ℝ) - ·)
  apply congrArg (I i).mean
  funext v
  have hx' := sub_nonneg.mpr (hx i v)
  have hz (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1 - x i v) :
      (∫ u in (0 : ℝ)..s, (windows x).accept i v u) = 0 := by
    have he : (∫ u in (0 : ℝ)..s, (windows x).accept i v u) = ∫ _ in (0 : ℝ)..s, (0 : ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le hs fun u hu ↦ ite_eq_left (hu.2.trans_le hs')
    simpa using he
  rcases le_total t (1 - x i v) with h | h
  · rw [hz _ ht h, max_eq_right (by linarith)]
  have hr := (windows x).reg i v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hr.int 0 (1 - x i v))
    (hr.int _ t), hz _ hx' le_rfl, zero_add, max_eq_left (by linarith)]
  rw [intervalIntegral.integral_congr_Ioo_of_le h (f := (windows x).accept i v)
    (g := fun _ ↦ (1 : ℝ))
    (fun u hu ↦ ite_eq_right (not_lt.mpr hu.1.le)), intervalIntegral.integral_const]
  simp only [smul_eq_mul, mul_one]
  ring

theorem windows_select (hx : ∀ i v, x i v ∈ Icc (0 : ℝ) 1) (i : Fin n) (v : ℝ) :
    select I (windows x) i v = Clock.area I x i (x i v) := by
  let b := 1 - x i v
  have hb : 0 ≤ b := sub_nonneg.mpr (hx i v).2
  have hb' : b ≤ 1 := sub_le_self _ (hx i v).1
  let F (t : ℝ) := (windows x).accept i v t * stock I (windows x) (univ.erase i) t
  have hr : Regular F := ((windows x).reg i v).mul
    (regular_of_continuous (cont_stock _ _ _))
  have he : (∫ u in (0 : ℝ)..b, F u) = ∫ _ in (0 : ℝ)..b, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_Ioo_of_le hb fun u hu ↦ ?_
    simp only [F, windows, ite_eq_left (show u < 1 - x i v from hu.2), zero_mul]
  have hf : (∫ u in b..1, F u) = ∫ u in b..1, Clock.others I x i (1 - u) := by
    refine intervalIntegral.integral_congr_Ioo_of_le hb' fun u hu ↦ ?_
    unfold F stock
    rw [show (windows x).accept i v u = 1 from ite_eq_right (not_lt.mpr hu.1.le), one_mul]
    exact prod_congr rfl fun j _ ↦ windows_survive I x (fun i v ↦ (hx i v).2) j
      (hb.trans hu.1.le)
  change (∫ u in (0 : ℝ)..1, F u) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hr.int 0 b) (hr.int _ 1),
    he, hf, intervalIntegral.integral_comp_sub_left (Clock.others I x i)]
  simp [b, Clock.area]

/-- Any feasible clock certificate gives an actual first-eligible table. -/
theorem table_of_clock (hn : 0 < n) {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1)
    (h : ∀ (w : Selector n) (s : Clock.Schedule I w c), c ≤ s.clock 1) :
    ∃ e : FirstEligible n, c * prophet I ≤ reward I (first e) := by
  obtain ⟨w, hw⟩ := exists_prophet_selector I hn
  obtain ⟨s⟩ := Clock.schedule_nonempty I w hc
  have hx (i v) : s.x i v ∈ Icc (0 : ℝ) 1 :=
    ⟨(s.duration i v).1, s.duration_le zero_le_one (h w s) i v⟩
  obtain ⟨e, he⟩ := date_to_position I (windows s.x)
  refine ⟨e, le_trans (le_of_eq ?_) he⟩
  rw [← hw]
  simp only [payment, windows_select I s.x hx, s.exactArea, Law.mean, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- The elementary clock estimate alone gives a first-eligible guarantee on
finite supports, independently of the numerical clock certificates. -/
theorem classical_le_c_first : 1 - Real.exp (-1) ≤ c_first := by
  refine le_c_first fun hn I ↦ table_of_clock I hn ?_ fun _ s ↦ s.basic_time le_rfl
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)),
    sub_lt_self _ (Real.exp_pos _)⟩

end ProphetSeparation.Date

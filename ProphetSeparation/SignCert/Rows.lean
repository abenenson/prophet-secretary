module

public import ProphetSeparation.SignCert.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditioning on the sure date

First integrate a dual combination with weight one. Only then bound the
correction with density W − 1, separately on each segment.
-/

@[expose] public section
noncomputable section
namespace ProphetSeparation.SignCert

open ProphetSeparation.SignCert (E M F D v q len b₀)
open Real intervalIntegral
open MeasureTheory (volume)

attribute [local fun_prop] cont_E cont_M

/-- The three coefficients of a separating functional. -/
structure Dual where
  α : ℝ
  β : ℝ
  e : ℝ

def Dual.form (d : Dual) (x y j : ℝ) := d.α*x + d.β*y + d.e*j

def J (g q : ℝ) (m : ℕ → ℝ) := g * (m 1 - 1/2 * m 0) + 1/2 * q * (m 1 - m 2)

def moments (P x : ℝ) (k : ℕ) := M P k x

def Dual.accept (d : Dual) (P X B x : ℝ) :=
  d.form (E P x - M P 0 x) (-(E P X * M P 1 x))
    (J (v P X B - F P X) (E P X) (moments P x))

def Dual.decline (d : Dual) (P X B x : ℝ) :=
  d.form (-M P 0 x) (F P X * M P 0 x - M P 1 x) (J (v P X B) 1 (moments P x))

def Dual.row (d : Dual) (P X B x : ℝ) :=
  d.form (c₁ P X B x) (c₂ P X B x) (jRow P X B x)

def Dual.baseline (d : Dual) (P X B : ℝ) :=
  let u := max X B
  let l := B - min X B
  let f := X - min X B
  let acc := fun k ↦ T P k B - T P k l
  let dec := fun k ↦ l * M P k B + U P k (D P X B) - T P k u
  d.form (F P B - F P l + f - acc 0 - dec 0)
    (F P X * dec 0 - dec 1 - E P X * acc 1)
    (J (v P X B - F P X) (E P X) acc + J (v P X B) 1 dec)

variable {P X B x a b : ℝ} {W : ℝ → ℝ} (d : Dual)

theorem Dual.row_accept (h : x ≤ X) :
    d.row P X B x = d.accept P X B (max (B-x) 0) := by
  simp only [row, accept, form, c₁, c₂, jRow, b₀, q, len, h, ↓reduceIte, J, moments]
  ring

theorem Dual.row_decline (h : X < x) :
    d.row P X B x = d.decline P X B (min (D P X B) (max x B)) := by
  simp only [row, decline, form, c₁, c₂, jRow, b₀, q, len, not_le.mpr h, ↓reduceIte, J,
    moments]
  ring

theorem Dual.row_idle (h : B ≤ x) (h' : x ≤ X) : d.row P X B x = d.α := by
  rw [d.row_accept h', max_eq_right (sub_nonpos.mpr h)]
  simp [accept, J, form, moments, M, E]

theorem Dual.cont_decline : Continuous (d.decline P X B) := by
  unfold decline form J moments
  fun_prop

private theorem piece_mul {f : ℝ → ℝ} (h : IntervalIntegrable W volume 0 1)
    (g : Domain P X B)
    (l : ∃ u : ℝ → ℝ, Continuous u ∧ ∀ x : ℝ, x ≤ X → f x = u x)
    (r : ∃ u : ℝ → ℝ, Continuous u ∧ ∀ x : ℝ, X < x → f x = u x) :
    IntervalIntegrable (fun x ↦ W x * f x) volume 0 1 := by
  obtain ⟨u,hu,h₁⟩ := l
  obtain ⟨v,hv,h₂⟩ := r
  have hx := g.sure.1.le
  have hx' := g.sure_le
  apply IntervalIntegrable.trans (b := X)
  · apply ((subint h le_rfl hx hx').mul_continuousOn hu.continuousOn).congr
    rw [Set.uIoc_of_le hx]
    exact fun x hy ↦ congrArg (W x * ·) (h₁ x hy.2).symm
  · apply ((subint h hx hx' le_rfl).mul_continuousOn hv.continuousOn).congr
    rw [Set.uIoc_of_le hx']
    exact fun x hy ↦ congrArg (W x * ·) (h₂ x hy.1).symm

theorem Dual.weighted (h : IntervalIntegrable W volume 0 1) (g : Domain P X B) :
    IntervalIntegrable (fun x ↦ W x * d.row P X B x) volume 0 1 := by
  apply piece_mul h g
  · refine ⟨fun x ↦ d.accept P X B (max (B-x) 0), ?_, fun _ hx ↦ d.row_accept hx⟩
    unfold accept form J moments
    fun_prop
  · exact ⟨_, d.cont_decline.comp
      (continuous_const.min (continuous_id'.max continuous_const)), fun _ hx ↦ d.row_decline hx⟩

theorem Dual.integrable (g : Domain P X B) :
    IntervalIntegrable (d.row P X B) volume 0 1 := by
  simpa using d.weighted (intervalIntegrable_const (c := (1 : ℝ))) g

theorem rows_integrable (w : Weight P X B W) (g : Domain P X B) :
    IntervalIntegrable (fun x ↦ W x * c₁ P X B x) volume 0 1 ∧
    IntervalIntegrable (fun x ↦ W x * c₂ P X B x) volume 0 1 ∧
    IntervalIntegrable (fun x ↦ W x * jRow P X B x) volume 0 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [Dual.row, Dual.form] using (Dual.mk 1 0 0).weighted (w.integrable g) g
  · simpa [Dual.row, Dual.form] using (Dual.mk 0 1 0).weighted (w.integrable g) g
  · simpa [Dual.row, Dual.form] using (Dual.mk 0 0 1).weighted (w.integrable g) g

theorem Dual.sign (w : Weight P X B W) (g : Domain P X B)
    (h₁ : (∫ x in (0 : ℝ)..1, W x * c₁ P X B x) = 0)
    (h₂ : (∫ x in (0 : ℝ)..1, W x * c₂ P X B x) = 0)
    (he : 0 ≤ d.e) (h : (∫ x in (0 : ℝ)..1, W x * d.row P X B x) < 0) :
    (∫ x in (0 : ℝ)..1, W x * jRow P X B x) < 0 := by
  obtain ⟨h₁', h₂', hj⟩ := rows_integrable w g
  have eq : (fun x ↦ W x * d.row P X B x) = fun x ↦
      d.α * (W x * c₁ P X B x) + d.β * (W x * c₂ P X B x) +
      d.e * (W x * jRow P X B x) := by
    ext
    unfold row form
    ring
  rw [eq, integral_add ((h₁'.const_mul _).add (h₂'.const_mul _)) (hj.const_mul _),
    integral_add (h₁'.const_mul _) (h₂'.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, h₁, h₂, mul_zero, mul_zero, zero_add, zero_add] at h
  exact lt_of_not_ge fun hn ↦ h.not_ge (mul_nonneg he hn)

theorem integral_M (P : ℝ) (k : ℕ) :
    (∫ x in a..b, M P k x) = T P k b - T P k a := by
  exact eq_sub_of_add_eq' (integral_add_adjacent_intervals
    ((cont_M P k).intervalIntegrable 0 a) ((cont_M P k).intervalIntegrable a b))

theorem integral_E (P : ℝ) : (∫ x in a..b, E P x) = F P b - F P a := by
  simp only [F, M, pow_zero, one_mul]
  exact eq_sub_of_add_eq' (integral_add_adjacent_intervals
    ((cont_E P).intervalIntegrable 0 a) ((cont_E P).intervalIntegrable a b))

theorem Dual.int_accept :
    (∫ x in a..b, d.accept P X B x) =
      d.form (F P b - F P a - (T P 0 b - T P 0 a)) (-(E P X * (T P 1 b - T P 1 a)))
        (J (v P X B - F P X) (E P X) (fun k ↦ T P k b - T P k a)) := by
  unfold accept form J moments
  simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
    [integral_add, integral_const_mul, integral_sub, integral_neg, integral_E, integral_M]

theorem Dual.int_decline :
    (∫ x in a..b, d.decline P X B x) =
      d.form (-(T P 0 b - T P 0 a)) (F P X * (T P 0 b - T P 0 a) - (T P 1 b - T P 1 a))
        (J (v P X B) 1 (fun k ↦ T P k b - T P k a)) := by
  unfold decline form J moments
  simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
    [integral_add, integral_const_mul, integral_sub, integral_neg, integral_M]

theorem Dual.row_middle (h₁ : max X B < x) (h₂ : x ≤ D P X B) :
    d.row P X B x = d.decline P X B x := by
  rw [d.row_decline ((le_max_left _ _).trans_lt h₁),
    max_eq_left ((le_max_right _ _).trans h₁.le), min_eq_right h₂]

theorem Dual.row_tail (g : Domain P X B) (h : D P X B < x) :
    d.row P X B x = d.decline P X B (D P X B) := by
  rw [d.row_decline ((le_max_left _ _).trans_lt (g.horizon.1.trans_lt h)),
    min_eq_left (h.le.trans (le_max_left _ _))]

theorem minmax_eq (X B : ℝ) : max X B - X = B - min X B := by
  rcases le_total X B with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, sub_self, sub_self]

set_option maxHeartbeats 500000 in
theorem Dual.unit_integral (g : Domain P X B) :
    (∫ x in (0 : ℝ)..1, d.row P X B x) = d.baseline P X B := by
  let w := min X B
  let u := max X B
  let D' := D P X B
  let f := d.row P X B
  have h₀ : 0 ≤ w := le_min g.sure.1.le g.stream.1.le
  have h₁ : w ≤ X := min_le_left _ _
  have h₂ : X ≤ u := le_max_left _ _
  have h₃ := g.horizon.1
  have h₄ := g.horizon.2
  have i := d.integrable g
  have i₀ := subint i le_rfl h₀ (h₁.trans g.sure_le)
  have i₁ := subint i h₀ h₁ g.sure_le
  have i₂ := subint i g.sure.1.le h₂ (h₃.trans h₄)
  have i₃ := subint i (g.sure.1.le.trans h₂) h₃ h₄
  have i₄ := subint i (g.stream.1.le.trans g.B_le) h₄ le_rfl
  have e₀ : (∫ x in (0 : ℝ)..w, f x) = ∫ x in 0..w, d.accept P X B (B-x) := by
    apply integral_congr_Ioo_of_le h₀
    intro x hx
    rw [show f x = _ from d.row_accept (hx.2.le.trans h₁),
      max_eq_left (sub_nonneg.mpr (hx.2.le.trans (min_le_right _ _)))]
  have e₁ : (∫ x in w..X, f x) = ∫ _ in w..X, d.α := by
    apply integral_congr_Ioo_of_le h₁
    intro x hx
    exact d.row_idle ((min_lt_iff.mp hx.1).resolve_left hx.2.not_gt).le hx.2.le
  have e₂ : (∫ x in X..u, f x) = ∫ _ in X..u, d.decline P X B B := by
    apply integral_congr_Ioo_of_le h₂
    intro x hx
    have hxB := (lt_max_iff.mp hx.2).resolve_left hx.1.not_gt
    rw [show f x = _ from d.row_decline hx.1, max_eq_right hxB.le, min_eq_right g.B_le]
  have e₃ : (∫ x in u..D', f x) = ∫ x in u..D', d.decline P X B x :=
    integral_congr_Ioo_of_le h₃ fun _ hx ↦ d.row_middle hx.1 hx.2.le
  have e₄ : (∫ x in D'..1, f x) = ∫ _ in D'..1, d.decline P X B D' :=
    integral_congr_Ioo_of_le h₄ fun _ hx ↦ d.row_tail g hx.1
  change (∫ x in (0 : ℝ)..1, f x) = _
  rw [← integral_add_adjacent_intervals (((i₀.trans i₁).trans i₂).trans i₃) i₄,
    ← integral_add_adjacent_intervals ((i₀.trans i₁).trans i₂) i₃,
    ← integral_add_adjacent_intervals (i₀.trans i₁) i₂,
    ← integral_add_adjacent_intervals i₀ i₁, e₀, e₁, e₂, e₃, e₄,
    integral_comp_sub_left, sub_zero, d.int_accept, d.int_decline,
    integral_const, integral_const, integral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  simp only [baseline, form, J, decline, moments, U, w, u, D', minmax_eq X B]
  ring

/-- The only correction with a varying row. -/
def Dual.middle (d : Dual) (P X B : ℝ) (W : ℝ → ℝ) (x : ℝ) :=
  (W x - 1) * d.decline P X B x

/-- Correction over a segment where the dual row is constant. -/
def mass (W : ℝ → ℝ) (a b : ℝ) := ∫ x in a..b, W x - 1

theorem Dual.middle_int (w : Weight P X B W) (g : Domain P X B) :
    IntervalIntegrable (d.middle P X B W) volume 0 1 :=
  (w.correction g le_rfl zero_le_one le_rfl).mul_continuousOn d.cont_decline.continuousOn

theorem Dual.reduce (w : Weight P X B W) (g : Domain P X B) :
    (∫ x in (0 : ℝ)..1, W x * d.row P X B x) =
      d.baseline P X B + mass W B (max X B) * d.α +
      mass W (D P X B) 1 * d.decline P X B (D P X B) +
      (∫ x in max X B..D P X B, d.middle P X B W x) := by
  let u := max X B
  let D' := D P X B
  let f := fun x ↦ (W x - 1) * d.row P X B x
  have h₀ := g.stream.1.le
  have h₁ : B ≤ u := le_max_right _ _
  have h₂ := g.horizon.1
  have h₃ := g.horizon.2
  have i : IntervalIntegrable f volume 0 1 :=
    d.weighted (w.correction g le_rfl zero_le_one le_rfl) g
  have i₀ := subint i le_rfl h₀ g.stream.2
  have i₁ := subint i h₀ h₁ (h₂.trans h₃)
  have i₂ := subint i (h₀.trans h₁) h₂ h₃
  have i₃ := subint i (h₀.trans g.B_le) h₃ le_rfl
  have e₀ : (∫ x in (0 : ℝ)..B, f x) = ∫ _ in (0 : ℝ)..B, (0 : ℝ) := by
    apply integral_congr_Ioo_of_le h₀
    intro x hx
    simp [f, w.initial x ⟨hx.1.le,hx.2.le⟩]
  have e₁ : (∫ x in B..u, f x) = ∫ x in B..u, (W x-1) * d.α := by
    apply integral_congr_Ioo_of_le h₁
    intro x hx
    exact congrArg ((W x - 1) * ·) (d.row_idle hx.1.le
      ((lt_max_iff.mp hx.2).resolve_right hx.1.not_gt).le)
  have e₂ : (∫ x in u..D', f x) = ∫ x in u..D', d.middle P X B W x :=
    integral_congr_Ioo_of_le h₂ fun x hx ↦
      congrArg ((W x-1) * ·) (d.row_middle hx.1 hx.2.le)
  have e₃ : (∫ x in D'..1, f x) = ∫ x in D'..1, (W x-1) * d.decline P X B D' :=
    integral_congr_Ioo_of_le h₃ fun x hx ↦ congrArg ((W x-1) * ·) (d.row_tail g hx.1)
  have he : (fun x ↦ W x * d.row P X B x) = fun x ↦ d.row P X B x + f x := by
    ext x
    unfold f
    ring
  rw [he, integral_add (d.integrable g) i, d.unit_integral g,
    ← integral_add_adjacent_intervals ((i₀.trans i₁).trans i₂) i₃,
    ← integral_add_adjacent_intervals (i₀.trans i₁) i₂,
    ← integral_add_adjacent_intervals i₀ i₁, e₀, e₁, e₂, e₃,
    integral_mul_const, integral_mul_const, integral_const, smul_eq_mul]
  unfold mass u D'
  ring

end ProphetSeparation.SignCert

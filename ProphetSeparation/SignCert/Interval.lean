module

public import ProphetSeparation.SignCert.Checker
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Semantics of closed dyadic intervals

The endpoints stand for exact integer multiples of the tick size. In particular
multiplication is signed even when both multiplicands straddle zero.
-/

@[expose] public section
noncomputable section
namespace ProphetSeparation.SignCert.Checker

/-- Tick count as a real number in the original units. -/
def val (z : ℤ) : ℝ := (z : ℝ) / (S : ℝ)

/-- Enclosure of a real scalar. -/
def I.Has (i : I) (x : ℝ) : Prop := val i.l ≤ x ∧ x ≤ val i.h

variable {i j : I} {x y : ℝ} {a b : ℤ}

theorem Spos : (0 : ℝ) < S := by norm_num [S]

@[simp] theorem val_zero : val 0 = 0 := by simp [val]
@[simp] theorem val_S : val S = 1 := div_self Spos.ne'
@[simp] theorem val_add (a b : ℤ) : val (a+b) = val a + val b := by simp [val, add_div]
@[simp] theorem val_neg (a : ℤ) : val (-a) = -val a := by simp [val, neg_div]
@[simp] theorem val_sub (a b : ℤ) : val (a-b) = val a - val b := by simp [val, sub_div]
@[simp] theorem val_le : val a ≤ val b ↔ a ≤ b := by simp [val, div_le_div_iff_of_pos_right Spos]
@[simp] theorem val_lt : val a < val b ↔ a < b := by simp [val, div_lt_div_iff_of_pos_right Spos]
@[simp] theorem val_nonneg : 0 ≤ val a ↔ 0 ≤ a := by simpa using (val_le (a := 0) (b := a))
@[simp] theorem val_pos : 0 < val a ↔ 0 < a := by simpa using (val_lt (a := 0) (b := a))

theorem val_min (a b : ℤ) : val (min a b) = min (val a) (val b) :=
  (show Monotone val from fun _ _ h ↦ val_le.mpr h).map_min
theorem val_max (a b : ℤ) : val (max a b) = max (val a) (val b) :=
  (show Monotone val from fun _ _ h ↦ val_le.mpr h).map_max

theorem pt_has (a : ℤ) : (pt a).Has (val a) := ⟨le_rfl, le_rfl⟩
theorem num_has (a : ℤ) : (num a).Has (a : ℝ) := by
  have e : val (a*S) = a := by
    simp only [val, Int.cast_mul, mul_div_cancel_right₀ _ Spos.ne']
  exact e ▸ pt_has (a*S)

theorem half_has : half.Has (1/2) := by norm_num [half, I.Has, val, S, pt]
theorem zero_has : (pt 0).Has 0 := by simpa using pt_has 0
theorem one_has : (num 1).Has 1 := by simpa using num_has 1
theorem unit_has (h : 0 ≤ x ∧ x ≤ 1) : unit.Has x := by simpa [unit, I.Has]

theorem I.Has.add (h : i.Has x) (g : j.Has y) : (i+j).Has (x+y) := by
  change val (i.l+j.l) ≤ _ ∧ _ ≤ val (i.h+j.h)
  rw [val_add, val_add]
  exact ⟨add_le_add h.1 g.1, add_le_add h.2 g.2⟩

theorem I.Has.neg (h : i.Has x) : (-i).Has (-x) := by
  change val (-i.h) ≤ _ ∧ _ ≤ val (-i.l)
  rw [val_neg, val_neg]
  exact ⟨neg_le_neg h.2, neg_le_neg h.1⟩

theorem I.Has.sub (h : i.Has x) (g : j.Has y) : (i-j).Has (x-y) := by
  rw [sub_eq_add_neg x]
  exact h.add g.neg

theorem I.Has.meet (h : i.Has x) (g : j.Has x) : (i.meet j).Has x := by
  simp only [I.Has, I.meet, val_max, val_min]
  exact ⟨max_le h.1 g.1, le_min h.2 g.2⟩

theorem floor_bound (a : ℤ) (hb : 0 < b) :
    val (a/b) ≤ val a / b := by
  rw [val, val, div_right_comm]
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  exact div_le_div_of_nonneg_right ((le_div_iff₀ hb').mpr
    (by exact_mod_cast Int.ediv_mul_le a hb.ne')) Spos.le

theorem ceil_bound (a : ℤ) (hb : 0 < b) :
    val a / b ≤ val ((a+b-1)/b) := by
  have e : a ≤ ((a+b-1)/b)*b := by
    have h := Int.emod_lt_of_pos (a+b-1) hb
    have e := Int.emod_add_mul_ediv (a+b-1) b
    rw [mul_comm b] at e
    omega
  unfold val
  rw [div_right_comm]
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hb').mpr (by exact_mod_cast e)) Spos.le

theorem val_prod (a b : ℤ) : val (a*b) / S = val a * val b := by
  simp only [val, Int.cast_mul]
  ring

theorem I.Has.mul (h : i.Has x) (g : j.Has y) : (i*j).Has (x*y) := by
  let l := min (min (i.l*j.l) (i.l*j.h)) (min (i.h*j.l) (i.h*j.h))
  let u := max (max (i.l*j.l) (i.l*j.h)) (max (i.h*j.l) (i.h*j.h))
  have hs : 0 < S := by decide
  have m : Monotone (fun x : ℝ ↦ x / S) := fun _ _ h ↦ div_le_div_of_nonneg_right h Spos.le
  refine ⟨(floor_bound l hs).trans ?_, le_trans ?_ (ceil_bound u hs)⟩
  · simp only [l, val_min, m.map_min, val_prod]
    have f (a : ℝ) : min (a*val j.l) (a*val j.h) ≤ a*y := by
      rcases le_total 0 a with ha | ha
      · exact min_le_of_left_le (mul_le_mul_of_nonneg_left g.1 ha)
      · exact min_le_of_right_le (mul_le_mul_of_nonpos_left g.2 ha)
    rcases le_total 0 y with hy | hy
    · exact min_le_of_left_le ((f _).trans (mul_le_mul_of_nonneg_right h.1 hy))
    · exact min_le_of_right_le ((f _).trans (mul_le_mul_of_nonpos_right h.2 hy))
  · simp only [u, val_max, m.map_max, val_prod]
    have f (a : ℝ) : a*y ≤ max (a*val j.l) (a*val j.h) := by
      rcases le_total 0 a with ha | ha
      · exact le_max_of_le_right (mul_le_mul_of_nonneg_left g.2 ha)
      · exact le_max_of_le_left (mul_le_mul_of_nonpos_left g.1 ha)
    rcases le_total 0 y with hy | hy
    · exact le_max_of_le_right ((mul_le_mul_of_nonneg_right h.2 hy).trans (f _))
    · exact le_max_of_le_left ((mul_le_mul_of_nonpos_right h.1 hy).trans (f _))

theorem val_ratio (a b : ℤ) : val (a*S) / b = val a / val b := by
  simp only [val, Int.cast_mul, mul_div_cancel_right₀ _ Spos.ne',
    div_div_div_cancel_right₀ Spos.ne']

theorem I.Has.div (h : i.Has x) (g : j.Has y) (hi : 0 ≤ i.l) (hj : 0 < j.l) :
    (i/j).Has (x/y) := by
  have hx := (val_nonneg.mpr hi).trans h.1
  have hy := (val_pos.mpr hj).trans_le g.1
  have hh := val_pos.mp (hy.trans_le g.2)
  refine ⟨(floor_bound (i.l*S) hh).trans ?_, le_trans ?_ (ceil_bound (i.h*S) hj)⟩
  · rw [val_ratio]
    exact div_le_div₀ hx h.1 hy g.2
  · rw [val_ratio]
    exact div_le_div₀ (hx.trans h.2) h.2 (val_pos.mpr hj) g.1

theorem I.Has.valid (h : i.Has x) : i.l ≤ i.h := val_le.mp (h.1.trans h.2)

theorem I.Has.center (h : i.Has x) : i.Has (val i.mid) := by
  have hv := h.valid
  simp only [I.Has, I.mid, val_le]
  omega

theorem I.Has.distance (h : i.Has x) : |x-val i.mid| ≤ val (i.h-i.mid) := by
  have hv := h.valid
  have e : i.mid-i.l ≤ i.h-i.mid := by unfold I.mid; omega
  have he := val_le.mpr e
  rw [val_sub, val_sub] at he
  rw [val_sub, abs_le]
  constructor <;> linarith [h.1, h.2]

theorem I.Has.radius (h : i.Has x) : |x| ≤ val i.rad := by
  rw [I.rad, val_max, val_neg, abs_le]
  exact ⟨neg_le.mp (le_max_of_le_left (neg_le_neg h.1)), le_max_of_le_right h.2⟩

theorem I.Has.absolute (h : i.Has x) : (⟨0, i.rad⟩ : I).Has |x| :=
  ⟨val_zero ▸ abs_nonneg _, h.radius⟩

theorem I.Has.coord (h : i.Has x) :
    ∃ r : ℝ, |r| ≤ 1 ∧ x = val i.mid + val (i.h-i.mid)*r := by
  have hd := h.distance
  by_cases hz : val (i.h-i.mid) = 0
  · rw [hz, abs_nonpos_iff] at hd
    exact ⟨0, by simp, by simpa using sub_eq_zero.mp hd⟩
  have hr := (abs_nonneg _).trans hd
  refine ⟨(x-val i.mid) / val (i.h-i.mid), ?_, ?_⟩
  · rw [abs_div, abs_of_nonneg hr, div_le_one (lt_of_le_of_ne hr (Ne.symm hz))]
    exact hd
  · rw [mul_div_cancel₀ _ hz]
    ring

theorem I.Has.down (h : i.Has x) (hx : x ≤ val i.mid) : i.low.Has x := ⟨h.1, hx⟩
theorem I.Has.up (h : i.Has x) (hx : val i.mid ≤ x) : i.high.Has x := ⟨hx, h.2⟩

end ProphetSeparation.SignCert.Checker

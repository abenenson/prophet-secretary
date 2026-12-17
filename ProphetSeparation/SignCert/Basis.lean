module

public import ProphetSeparation.SignCert.Bounds
public import ProphetSeparation.SignCert.Affine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Correctness of the dyadic basis bounds

The two directed recursions start at index 16. Their quotient encloses
each unit moment at the common expansion point.
-/

@[expose] public section
noncomputable section
namespace ProphetSeparation.SignCert.Checker

open ProphetSeparation.SignCert (M)
open Real

/-- Valid expansion argument, in ticks. -/
def Valid (s : ℤ) := 0 ≤ s ∧ s ≤ 4*S

def stepI (s : ℤ) (n j : ℕ) : I :=
  ⟨normMoment s.toNat false n j, normMoment s.toNat true n j⟩

variable {s : ℤ} {j : ℕ}

theorem Valid.real (hs : Valid s) : val s ∈ Set.Icc (0 : ℝ) 4 := by
  refine ⟨val_nonneg.mpr hs.1, (val_le.mpr hs.2).trans ?_⟩
  norm_num [val, S]

theorem step_eq (hs : Valid s) (n j : ℕ) :
    stepI s (n+1) j =
      let i := stepI s n (j+1)
      let d := S * (j+1 : ℤ)
      ⟨S + (i.l*s)/d, S + (i.h*s + d - 1)/d⟩ := by
  have h : 1 ≤ normMoment s.toNat true n (j+1) * s.toNat + 70368744177664 * (j+1) := by
    omega
  simp only [stepI, normMoment, Bool.false_eq_true, ↓reduceIte, Int.natCast_add,
    Int.natCast_ediv, Int.natCast_mul, Int.toNat_of_nonneg hs.1, Int.natCast_one,
    Int.ofNat_sub h, S]
  norm_num

theorem step_has (hs : Valid s) (n j : ℕ) (e : j + n = 16) :
    (stepI s n j).Has (H (val s) j) := by
  induction n generalizing j with
  | zero =>
    simp only [Nat.add_zero] at e
    subst j
    have h := H_start _ hs.real
    change val S ≤ _ ∧ _ ≤ val 140737488355328
    rw [val_S, show val 140737488355328 = 2 by norm_num [val, S]]
    exact h
  | succ n ih =>
    have h := ih (j+1) (by omega)
    let d := S * (j+1 : ℤ)
    have hd : 0 < d := mul_pos (by decide : 0 < S) (by omega)
    have f (a : ℤ) : val (a*s) / d = val s * val a / (j+1 : ℝ) := by
      have := Spos
      simp only [val, d, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one]
      field_simp
    have m : Monotone (fun x : ℝ ↦ val s * x / (j+1 : ℝ)) :=
      fun _ _ h ↦ div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hs.real.1)
        (by positivity)
    rw [step_eq hs, H_rec]
    simp only [I.Has, val_add, val_S, add_le_add_iff_left]
    constructor
    · exact (floor_bound _ hd).trans ((f _).le.trans (m h.1))
    · exact (m h.2).trans ((f _).ge.trans (ceil_bound _ hd))

theorem h_has (hs : Valid s) (hj : j ≤ 16) :
    (h s j).Has (H (val s) j) :=
  step_has hs (16-j) j (by omega)

theorem h_pos (s : ℤ) (j : ℕ) : 0 < (h s j).l := by
  change 0 < (↑(normMoment s.toNat false (16-j) j) : ℤ)
  norm_cast
  cases 16-j
  · simp [normMoment]
  · rw [normMoment]
    exact Nat.add_pos_left (by decide) _

theorem upper_mono {a b : ℕ} (hab : a ≤ b) (n j : ℕ) :
    normMoment a true n j ≤ normMoment b true n j := by
  induction n generalizing j with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [normMoment, ↓reduceIte]
    exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.sub_le_sub_right
      (Nat.add_le_add_right (Nat.mul_le_mul (ih _) hab) _) _)) _

theorem negExp_pos (hs : Valid s) : 0 < (negExp s).l := by
  change 0 < (1*S)*S / (h s 0).h
  have e : (h s 0).h ≤ (h (4*S) 0).h :=
    Int.ofNat_le.mpr (upper_mono (Int.toNat_le_toNat hs.2) _ _)
  have h0 := (h_has hs (j := 0) (by decide)).valid
  have h1 := (h_pos s 0).trans_le h0
  have h2 : (h (4*S) 0).h ≤ (1*S)*S := by decide +kernel
  exact (Int.le_ediv_iff_mul_le h1).mpr (by simpa using e.trans h2)

theorem negExp_has (hs : Valid s) : (negExp s).Has (exp (-val s)) := by
  rw [exp_neg, ← one_div]
  exact one_has.div (h_has hs (j := 0) (by decide)) (by decide) (h_pos _ _)

theorem encPhi_has (hs : Valid s) (hj : j ≤ 15) :
    (encPhi s j).Has (SignCert.phi j (val s)) := by
  have k := h_has hs (j := j+1) (by omega)
  have p := (num_has (j+1)).mul (h_has hs (j := 0) (by decide))
  have e : 0 < (num (j+1) * h s 0).l := by
    have hp := h_pos s 0
    have hv := (h_has hs (j := 0) (by decide)).valid
    let t := (j+1 : ℤ)*S
    have ht : S ≤ t := by unfold t S; omega
    have hs' : 0 < S := by decide
    have hl := (le_mul_of_one_le_right (hs'.le.trans ht) hp)
    have hh := (le_mul_of_one_le_right (hs'.le.trans ht) (hp.trans_le hv))
    change 0 < min (min (t*(h s 0).l) (t*(h s 0).h))
      (min (t*(h s 0).l) (t*(h s 0).h)) / S
    apply (Int.le_ediv_iff_mul_le hs').mpr
    rw [zero_add, one_mul, min_self]
    exact ht.trans (le_min hl hh)
  have r := k.div p (h_pos _ _).le e
  have id : H (val s) (j+1) / (↑((j : ℤ)+1) * H (val s) 0) =
      SignCert.phi j (val s) := by
    rw [H, H]
    push_cast
    field_simp
  exact id ▸ r

theorem negExp_interval {t : I} {x : ℝ} (h : t.Has x) (hl : 0 ≤ t.l) (hh : t.h ≤ 4*S) :
    (⟨(negExp t.h).l, (negExp t.l).h⟩ : I).Has (exp (-x)) := by
  have h₁ := negExp_has (s := t.h) ⟨hl.trans h.valid, hh⟩
  have h₂ := negExp_has (s := t.l) ⟨hl, h.valid.trans hh⟩
  exact ⟨h₁.1.trans (exp_le_exp.mpr (neg_le_neg h.2)),
    (exp_le_exp.mpr (neg_le_neg h.1)).trans h₂.2⟩

theorem posExp_has {t : I} {x : ℝ} (h : t.Has x) (hl : 0 ≤ t.l) (hh : t.h ≤ 4*S) :
    (posExp t).Has (exp x) := by
  have e := one_has.div (negExp_interval h hl hh) (by decide)
    (negExp_pos (s := t.h) ⟨hl.trans h.valid, hh⟩)
  simpa [posExp, exp_neg, one_div] using e

theorem valid_iff : Valid s ↔ val s ∈ Set.Icc (0 : ℝ) 4 := by
  refine ⟨Valid.real, fun h ↦ ⟨val_nonneg.mp h.1, val_le.mp (h.2.trans ?_)⟩⟩
  norm_num [val, S]

theorem arg_has {a : A} {r : Coord} {x : ℝ} (h : a.Has r x)
    (hx : x ∈ Set.Icc (0 : ℝ) 4) : (arg a).Has x := by
  refine h.box.meet ⟨by simpa using hx.1, hx.2.trans ?_⟩
  norm_num [val, S]

theorem arg_mid {a : A} {r : Coord} {x : ℝ} (h : a.Has r x)
    (hx : x ∈ Set.Icc (0 : ℝ) 4) : Valid (arg a).mid := by
  have h' := (arg_has h hx).center
  exact ⟨(le_max_right _ _).trans (val_le.mp h'.1), (val_le.mp h'.2).trans (min_le_right _ _)⟩

theorem bound_zero {i : I} {x y : ℝ} (h : i.Has x) (hy : y ∈ Set.Icc (0 : ℝ) x) :
    (⟨0, i.h⟩ : I).Has y := ⟨by simpa using hy.1, hy.2.trans h.2⟩

theorem square_pos {a : ℤ} (ha : 0 ≤ a) :
    0 ≤ (half * pt a * pt a).l := by
  have h (i j : I) (hi : 0 ≤ i.l) (hj : 0 ≤ j.l) (hi' : i.l ≤ i.h) (hj' : j.l ≤ j.h) :
      0 ≤ (i*j).l := by
    apply Int.ediv_nonneg _ (by decide : 0 ≤ S)
    exact le_min (le_min (mul_nonneg hi hj) (mul_nonneg hi (hj.trans hj')))
      (le_min (mul_nonneg (hi.trans hi') hj) (mul_nonneg (hi.trans hi') (hj.trans hj')))
  exact h _ _ (h _ _ (by decide) ha half_has.valid (pt_has _).valid) ha
    (half_has.mul (pt_has _)).valid (pt_has _).valid

theorem encE_has {a : A} {r : Coord} {x : ℝ} (h : a.Has r x)
    (hx : x ∈ Set.Icc (0 : ℝ) 4) : (encE a).Has r (exp (-x)) := by
  let t := arg a
  have ht := arg_has h hx
  have hl : Valid t.l := ⟨le_max_right _ _, ht.valid.trans (min_le_right _ _)⟩
  have e := negExp_has (arg_mid h hx)
  have k := negExp_has hl
  have b := exp_tangent ht.center.1 ht.1
  have hsq := sq_le_sq.mpr (ht.distance.trans (le_abs_self _))
  have hb := b.2.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsq (exp_pos _).le) (by norm_num))
  have i := pt_has (t.h-t.mid)
  have m := ((half_has.mul i).mul i).mul k
  have m' := bound_zero m ⟨b.1, hb.trans (le_of_eq (by unfold t; ring))⟩
  have result := (e.const.sub (e.scale (h.sub (pt_has t.mid).const))).add m'.const
  convert result using 1
  · rfl
  unfold t
  ring

theorem g_has (hs : Valid s) (hj : j ≤ 14) (dif : Bool) :
    (if dif then encPhi s j - encPhi s (j+1) else encPhi s j).Has (basis j dif (val s)) := by
  cases dif
  · exact encPhi_has hs (by omega)
  · exact (encPhi_has hs (j := j) (by omega)).sub (encPhi_has hs (by omega))

theorem approx_has {a : A} {r : Coord} {x : ℝ} (h : a.Has r x)
    (hx : x ∈ Set.Icc (0 : ℝ) 4) (hj : j ≤ 13) (dif : Bool) :
    (approx a j dif).Has r (basis j dif x) := by
  let t := arg a
  let u : ℤ := if dif then (j+3)*(j+4) else j+3
  have hu : 0 < (num u).l := by
    change 0 < u*S
    apply mul_pos _ (by decide : 0 < S)
    unfold u
    split <;> positivity
  have eu : (u : ℝ) = if dif then ((j : ℝ)+3)*(j+4) else j+3 := by
    unfold u
    split <;> push_cast <;> rfl
  have ht := arg_has h hx
  have hs := arg_mid h hx
  have q := pt_has (t.h-t.mid)
  have hq : 0 ≤ t.h-t.mid := sub_nonneg.mpr (val_le.mp ht.center.2)
  have m := ((half_has.mul q).mul q).div (num_has u) (square_pos hq) hu
  rw [eu] at m
  have b := basis_tangent j dif (val t.mid) hs.real.1 hx.1 ht.distance
  have res := ((g_has hs (j := j) (by omega) dif).const.sub
    ((g_has hs (j := j+1) (by omega) dif).scale (h.sub (pt_has t.mid).const))).add
    (bound_zero m b).const
  convert res using 1
  · rfl
  · unfold t
    ring

theorem power_has {a : A} {r : Coord} {x : ℝ} (h : a.Has r x) (k : ℕ) :
    (power a k).Has r (x^(k+1)) := by
  induction k with
  | zero => simpa [power]
  | succ i ih =>
    rw [power, pow_succ x (i+1)]
    exact ih.mul h

theorem moment_base {p a : A} {r : Coord} {P x : ℝ} (hp : p.Has r P) (ha : a.Has r x)
    (hx : P*x ∈ Set.Icc (0 : ℝ) 4) (hj : j ≤ 12) :
    (moment p a .base j).Has r (M P j x) := by
  rw [M_scale]
  exact (power_has ha j).mul (approx_has (hp.mul ha) hx (j := j) (by omega) false)

theorem moment_integrated {p a : A} {r : Coord} {P x : ℝ} (hp : p.Has r P) (ha : a.Has r x)
    (hx : P*x ∈ Set.Icc (0 : ℝ) 4) (hj : j ≤ 12) :
    (moment p a .integrated j).Has r (T P j x) := by
  rw [T_scale]
  exact ((power_has ha j).mul ha).mul (approx_has (hp.mul ha) hx (j := j) (by omega) true)

theorem moment_tail {p a : A} {r : Coord} {P x : ℝ} (hp : p.Has r P) (ha : a.Has r x)
    (hx : P*x ∈ Set.Icc (0 : ℝ) 4) (hj : j ≤ 12) :
    (moment p a .tail j).Has r (U P j x) := by
  rw [U_scale]
  exact (power_has ha j).mul ((approx_has (hp.mul ha) hx (j := j) (by omega) true).add
    ((has_one.sub ha).mul (approx_has (hp.mul ha) hx (j := j+1) (by omega) false)))

end ProphetSeparation.SignCert.Checker

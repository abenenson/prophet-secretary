module

public import ProphetSeparation.SignCert.Basis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Enclosures for price tests and the crossing horizon
-/

@[expose] public section
noncomputable section
namespace ProphetSeparation.SignCert.Checker

open ProphetSeparation.SignCert (L z)
open Real

/-- Tick bounds, including both endpoints. -/
def I.Range (i : I) (n : ℤ) := 0 ≤ i.l ∧ i.h ≤ n

variable {i k : I} {x y : ℝ} {a b : ℤ}

theorem meet_range (i : I) : (i.meet unit).Range S :=
  ⟨le_max_right _ _, min_le_right _ _⟩

theorem meet_range' (i : I) : (unit.meet i).Range S :=
  ⟨le_max_left _ _, min_le_left _ _⟩

theorem I.Has.prod_range (hi : i.Has x) (hk : k.Has y)
    (ri : i.Range (4*S)) (rk : k.Range S) : (i*k).Range (4*S) := by
  have h (u v : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u ≤ 4*S) (hv' : v ≤ S) :
      0 ≤ u*v ∧ u*v ≤ 4*S*S :=
    ⟨mul_nonneg hu hv, mul_le_mul hu' hv' hv (hu.trans hu')⟩
  have a := h _ _ ri.1 rk.1 (hi.valid.trans ri.2) (hk.valid.trans rk.2)
  have b := h _ _ ri.1 (rk.1.trans hk.valid) (hi.valid.trans ri.2) rk.2
  have c := h _ _ (ri.1.trans hi.valid) rk.1 ri.2 (hk.valid.trans rk.2)
  have d := h _ _ (ri.1.trans hi.valid) (rk.1.trans hk.valid) ri.2 rk.2
  have hs : 0 < S := by decide
  refine ⟨Int.ediv_nonneg (le_min (le_min a.1 b.1) (le_min c.1 d.1)) hs.le, ?_⟩
  have e := max_le (max_le a.2 b.2) (max_le c.2 d.2)
  change (max (max (i.l*k.l) (i.l*k.h)) (max (i.h*k.l) (i.h*k.h))+S-1)/S ≤ 4*S
  unfold S at e ⊢
  omega

theorem I.Has.posExp (hi : i.Has x) (hk : k.Has y)
    (ri : i.Range (4*S)) (rk : k.Range S) : (Checker.posExp (i*k)).Has (exp (x*y)) := by
  have h := hi.prod_range hk ri rk
  exact posExp_has (hi.mul hk) h.1 h.2

theorem encF_has (hi : i.Has x) (hk : k.Has y) (ri : i.Range (4*S)) (rk : k.Range S) :
    (encF i k).Has (SignCert.F x y) := by
  have e (p t : ℤ) (hp : Valid p) (ht : 0 ≤ t ∧ t ≤ S) :
      let m := pt p * pt t
      val (pt t * encPhi m.h 0).l ≤ SignCert.F (val p) (val t) ∧
        SignCert.F (val p) (val t) ≤ val (pt t * encPhi m.l 0).h := by
    let m := pt p * pt t
    have hm := (pt_has p).mul (pt_has t)
    have h := (pt_has p).prod_range (pt_has t) hp ht
    have vl : Valid m.l := ⟨h.1, hm.valid.trans h.2⟩
    have vh : Valid m.h := ⟨h.1.trans hm.valid, h.2⟩
    have ml := (pt_has t).mul (encPhi_has vl (j := 0) (by decide))
    have mh := (pt_has t).mul (encPhi_has vh (j := 0) (by decide))
    have ha : Antitone (SignCert.phi 0) := M_antitone 1 0 zero_le_one
    dsimp only
    unfold SignCert.F
    rw [M_scale, pow_one]
    exact ⟨mh.1.trans (mul_le_mul_of_nonneg_left (ha hm.2) (val_nonneg.mpr ht.1)),
      (mul_le_mul_of_nonneg_left (ha hm.1) (val_nonneg.mpr ht.1)).trans ml.2⟩
  have hy := val_nonneg.mpr rk.1
  have h := e i.h k.l ⟨ri.1.trans hi.valid, ri.2⟩ ⟨rk.1, hk.valid.trans rk.2⟩
  have g := e i.l k.h ⟨ri.1, hi.valid.trans ri.2⟩ ⟨rk.1.trans hk.valid, rk.2⟩
  exact ⟨h.1.trans ((M_antitone _ 0 hy hi.2).trans (M_mono x _ 0 hy hk.1)),
    ((M_mono x _ 0 (hy.trans hk.1) hk.2).trans
      (M_antitone _ 0 (hy.trans (hk.1.trans hk.2)) hi.1)).trans g.2⟩

theorem I.Has.nonneg_mul (hi : i.Has x) (hk : k.Has y) (hl : 0 ≤ i.l) (hl' : 0 ≤ k.l) :
    0 ≤ (i*k).l := by
  apply Int.ediv_nonneg _ (by decide : 0 ≤ S)
  exact le_min (le_min (mul_nonneg hl hl') (mul_nonneg hl (hl'.trans hk.valid)))
    (le_min (mul_nonneg (hl.trans hi.valid) hl')
      (mul_nonneg (hl.trans hi.valid) (hl'.trans hk.valid)))

theorem LR_has {a : A} {r : Coord} (h : a.Has r x)
    (hx : x ∈ Set.Icc (0 : ℝ) (3/4)) : (LR a).Has r (L x) := by
  let t := a.box.meet ⟨0,3*S/4⟩
  have ht : t.Has x := h.box.meet ⟨by simpa using hx.1,
    hx.2.trans (by norm_num [val, S])⟩
  have hl : 0 ≤ t.h := val_nonneg.mp (hx.1.trans ht.2)
  have hh : t.h ≤ 3*S/4 := min_le_right _ _
  have hu : val t.h < 1 := (val_le.mpr hh).trans_lt (by norm_num [val, S])
  have hd : 0 < (num 4 * (num 1-pt t.h)).l := by
    change 0 < min (min (4*S*(1*S + -t.h)) (4*S*(1*S + -t.h)))
      (min (4*S*(1*S + -t.h)) (4*S*(1*S + -t.h))) / S
    unfold S at hh ⊢
    omega
  have i := pt_has t.h
  have b := ((i.mul i).mul i).div ((num_has 4).mul (one_has.sub i))
    ((i.mul i).nonneg_mul i (i.nonneg_mul i hl hl) hl) hd
  have c := one_has.div (num_has 3) (by decide) (by decide)
  norm_num only [Int.cast_ofNat] at b c
  have rem := bound_zero b (L_bounds hx.1 ht.2 hu)
  have p := (has_one.add (half_has.scale h)).add ((c.scale h).mul h)
  have res := p.add rem.const
  rw [add_sub_cancel] at res
  exact res

variable {r : Coord} {p w b : A} {P X B : ℝ}

theorem Z_factor (h : w.Has r x) (hx : x ∈ Set.Icc (0 : ℝ) 4) :
    let t := arg w
    let f := encPhi t.mid
    let d := pt (t.h - t.mid)
    (const (f 0-f 1) - scale (f 1-f 2) (w-const t.ctr) +
      const ⟨0, (d*d/num 24).h⟩).Has r (basis 0 true x) := by
  let t := arg w
  have ht := arg_has h hx
  have hs := arg_mid h hx
  have q := pt_has (t.h-t.mid)
  have hq : 0 ≤ t.h-t.mid := sub_nonneg.mpr (val_le.mp ht.center.2)
  have m := (q.mul q).div (num_has 24) (q.nonneg_mul q hq hq) (by decide)
  norm_num only [Int.cast_ofNat] at m
  have hb := basis_tangent 0 true (val t.mid) hs.real.1 hx.1 ht.distance
  norm_num only [Nat.cast_zero, zero_add, ↓reduceIte] at hb
  have k := bound_zero m ⟨hb.1, hb.2.trans (le_of_eq (by unfold t; ring))⟩
  have res := ((g_has hs (j := 0) (by decide) true).const.sub
    ((g_has hs (j := 1) (by decide) true).scale (h.sub (pt_has t.mid).const))).add k.const
  convert res using 1
  · rfl
  · ring

theorem ratio_has (hw : w.Has r x) (hb : b.Has r B)
    (hx : 0 ≤ x) (hx' : x ≤ B) (hB : B ∈ Set.Ioc (0 : ℝ) 1)
    (hl : S/32 ≤ (b.box.meet unit).l) :
    let bi := b.box.meet unit
    let wi := w.box.meet unit
    let q := wi.ctr / bi.ctr
    let inv := num 1 / bi.ctr
    let lin := scale inv (w - scale q (b - const bi.ctr))
    let rb := unit.meet (wi / bi)
    (clip (lin - const ((bi-bi.ctr)*inv*(rb-q))) rb).Has r (x/B) := by
  let bi := b.box.meet unit
  let wi := w.box.meet unit
  have ib := hb.box.meet (unit_has ⟨hB.1.le, hB.2⟩)
  have iw := hw.box.meet (unit_has ⟨hx, hx'.trans hB.2⟩)
  have lb : 0 < bi.l := lt_of_lt_of_le (by decide : 0 < S/32) hl
  have lc : 0 < bi.mid := lb.trans_le (val_le.mp ib.center.1)
  have cw := pt_has wi.mid
  have cb := pt_has bi.mid
  have hq := cw.div cb ((meet_range _).1.trans (val_le.mp iw.center.1)) lc
  have hi := one_has.div cb (by decide) lc
  have hr := (unit_has ⟨div_nonneg hx hB.1.le, (div_le_one hB.1).mpr hx'⟩).meet
    (iw.div ib (meet_range _).1 lb)
  have lin := hi.scale (hw.sub (hq.scale (hb.sub cb.const)))
  have rem := ((ib.sub cb).mul hi).mul (hr.sub hq)
  have eq : 1 / val bi.mid * (x - val wi.mid / val bi.mid * (B - val bi.mid)) -
      (B - val bi.mid) * (1 / val bi.mid) * (x/B - val wi.mid / val bi.mid) = x/B := by
    have := val_pos.mpr lc
    have := hB.1
    field_simp
    ring
  have res := lin.sub rem.const
  rw [eq] at res
  exact res.clip hr

theorem Z_has (d : Domain P X B) (hp : p.Has r P) (hw : w.Has r (min X B))
    (hb : b.Has r B) (first : Bool) (hord : first = false → B ≤ X) :
    (Z p w b first).Has r (z P X B) := by
  have hB := d.stream
  have hm : 0 ≤ min X B := le_min d.sure.1.le hB.1.le
  have hb' : min X B ≤ B := min_le_right _ _
  have ht : P * min X B ∈ Set.Icc (0 : ℝ) 4 :=
    ⟨mul_nonneg d.mass.1.le hm,
      (mul_le_of_le_one_right d.mass.1.le (hb'.trans hB.2)).trans
        (d.mass.2.trans (by norm_num))⟩
  have hf := Z_factor (hp.mul hw) ht
  cases first
  · have e : z P X B = min X B * basis 0 true (P * min X B) := by
      simp only [z]
      rw [min_eq_right (hord rfl), pow_two, mul_div_cancel_right₀ _ hB.1.ne']
      rfl
    rw [e]
    exact hw.mul hf
  · simp only [Z, ↓reduceIte]
    split
    · have ib := hb.box.meet (unit_has ⟨hB.1.le, hB.2⟩)
      apply I.Has.const
      refine ⟨by simpa using d.z_bounds.1.1, d.z_bounds.1.2.trans ?_⟩
      refine (div_le_div_of_nonneg_right ib.2 (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
      let a := (b.box.meet unit).h
      have h : a ≤ (a/2+1)*2 := by omega
      change val a / 2 ≤ val (a/2+1)
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      simpa [mul_two] using val_le.mpr h
    · next hl =>
        have hr := ratio_has hw hb hm hb' hB (le_of_not_gt hl)
        have e : z P X B = min X B * (min X B / B) * basis 0 true (P * min X B) := by
          simp only [z, basis, ↓reduceIte, pow_two, mul_div_assoc]
        rw [e]
        exact (hw.mul hr).mul hf

end ProphetSeparation.SignCert.Checker

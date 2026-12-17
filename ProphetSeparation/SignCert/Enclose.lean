module

public import ProphetSeparation.SignCert.Price
public import ProphetSeparation.SignCert.Rows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Dual enclosures

The unit-weight part is kept affine until the three rows are combined.
Each correction uses the interval product of the integrated weight
and a bound on the combined row.
-/

@[expose] public section
noncomputable section
namespace ProphetSeparation.SignCert.Checker

open ProphetSeparation.SignCert (D z v)
open Real intervalIntegral
open MeasureTheory (volume)

def Hint.coeffs (d : Hint) : Dual := ⟨val d.α, val d.β, if d.sign then 1 else 0⟩

variable {P X B x y z' : ℝ} {W : ℝ → ℝ} {r : Coord} {p b u l idle price pa gap v' D' : A}
  {pi : I} (d : Hint)

theorem Hint.apply_has (hx : p.Has r x) (hy : b.Has r y) (hz : u.Has r z') :
    (d.apply p b u).Has r (d.coeffs.form x y z') := by
  have h := ((pt_has d.α).scale hx).add ((pt_has d.β).scale hy)
  cases e : d.sign
  · simpa [Hint.apply, Hint.coeffs, Dual.form, e] using h.add has_zero
  · simpa [Hint.apply, Hint.coeffs, Dual.form, e] using h.add hz

theorem loss_has {m : ℕ → A} {f : ℕ → ℝ} (hx : p.Has r x) (hy : b.Has r y)
    (hm : ∀ k ≤ 2, (m k).Has r (f k)) : (loss p b m).Has r (J x y f) :=
  (hx.mul ((hm 1 (by decide)).sub (half_has.scale (hm 0 (by decide))))).add
    ((half_has.scale hy).mul ((hm 1 (by decide)).sub (hm 2 (by decide))))

theorem mass_arg (g : Domain P X B) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    P*x ∈ Set.Icc (0 : ℝ) 4 :=
  ⟨mul_nonneg g.mass.1.le hx.1, (mul_le_of_le_one_right g.mass.1.le hx.2).trans
    (g.mass.2.trans (by norm_num))⟩

theorem decline_has (g : Domain P X B) (hp : p.Has r P)
    (hprice : price.Has r (SignCert.F P X)) (hv : v'.Has r (v P X B))
    (hu : u.Has r x) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (decline d price v' (moment p u .base)).Has (d.coeffs.decline P X B x) := by
  have h (k : ℕ) (hk : k ≤ 2) : (moment p u .base k).Has r (moments P x k) :=
    moment_base hp hu (mass_arg g hx) (by omega)
  exact (d.apply_has (h 0 (by decide)).neg
    ((hprice.mul (h 0 (by decide))).sub (h 1 (by decide))) (loss_has hv has_one h)).box

theorem baseline_has (g : Domain P X B) (hp : p.Has r P) (hb : b.Has r B)
    (hu : u.Has r (max X B)) (hl : l.Has r (B-min X B)) (hi : idle.Has r (X-min X B))
    (hprice : price.Has r (SignCert.F P X)) (ha : pa.Has r (SignCert.E P X))
    (hgap : gap.Has r (v P X B - SignCert.F P X)) (hv : v'.Has r (v P X B))
    (hd : D'.Has r (D P X B)) :
    (baseline d p b u l idle price pa gap v' D').Has r (d.coeffs.baseline P X B) := by
  have hm := le_min g.sure.1.le g.stream.1.le
  have hB := mass_arg g ⟨g.stream.1.le, g.stream.2⟩
  have hL := mass_arg g (x := B-min X B) ⟨sub_nonneg.mpr (min_le_right _ _),
    (sub_le_self _ hm).trans g.stream.2⟩
  have hU := mass_arg g ⟨g.stream.1.le.trans (le_max_right _ _), g.horizon.1.trans g.horizon.2⟩
  have hD := mass_arg g ⟨g.stream.1.le.trans g.B_le, g.horizon.2⟩
  have acc (k : ℕ) (hk : k ≤ 2) :=
    (moment_integrated hp hb hB (j := k) (by omega)).sub
      (moment_integrated hp hl hL (j := k) (by omega))
  have dec (k : ℕ) (hk : k ≤ 2) :=
    ((hl.mul (moment_base hp hb hB (j := k) (by omega))).add
      (moment_tail hp hd hD (j := k) (by omega))).sub
      (moment_integrated hp hu hU (j := k) (by omega))
  have sure := (moment_base hp hb hB (j := 0) (by decide)).sub
    (moment_base hp hl hL (j := 0) (by decide))
  have a := ((sure.add hi).sub (acc 0 (by decide))).sub (dec 0 (by decide))
  have b' := ((hprice.mul (dec 0 (by decide))).sub (dec 1 (by decide))).sub
    (ha.mul (acc 1 (by decide)))
  have c := (loss_has hgap ha (fun k hk ↦ acc k hk)).add
    (loss_has hv has_one (fun k hk ↦ dec k hk))
  exact d.apply_has a b' c

theorem idle_has (g : Domain P X B) (w : Weight P X B W)
    (hp : pi.Has P) (rp : pi.Range (4*S)) (hi : idle.Has r (X-min X B))
    (first : Bool) (ho : first = true → X ≤ B) :
    (if first then pt 0 else
      (⟨0, (half * (unit.meet idle.box) * (posExp (pi*(unit.meet idle.box)) - num 1)).h⟩ : I)
        * pt d.α).Has (mass W B (max X B) * d.coeffs.α) := by
  cases first
  · have hm := w.middle_mass g (a := B) le_rfl (le_max_right _ _) g.horizon.1
    have he : max X B - B = X-min X B := by
      rw [max_comm, minmax_eq, min_comm]
    rw [sub_self, mul_zero, exp_zero, he] at hm
    have hx : X - min X B ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (min_le_left _ _), (sub_le_self _ (le_min g.sure.1.le
        g.stream.1.le)).trans g.sure_le⟩
    have i := (unit_has hx).meet hi.box
    have h := (half_has.mul i).mul ((hp.posExp i rp (meet_range' _)).sub one_has)
    exact (bound_zero h ⟨hm.1, hm.2.trans (le_of_eq (by ring))⟩).mul (pt_has d.α)
  · rw [max_eq_right (ho rfl)]
    simpa [mass] using zero_has

theorem tail_has (g : Domain P X B) (w : Weight P X B W)
    (hp : pi.Has P) (rp : pi.Range (4*S)) (hd : D'.Has r (D P X B))
    (hi : idle.Has r (X-min X B)) {extra : A} (he : extra.Has r (D P X B - max X B)) :
    let id := unit.meet idle.box
    let ex := unit.meet extra.box
    let tail := num 1 - unit.meet D'.box
    let top := posExp (pi * unit.meet (id+ex))
    (⟨(encF pi (pt tail.h) - pt tail.h).l, (tail * (top - num 1)).h⟩ : I).Has
      (mass W (D P X B) 1) := by
  have hb := g.stream.1.le
  have hu := hb.trans (le_max_right X B)
  have hD := hb.trans g.B_le
  have ht := one_has.sub ((unit_has ⟨hD,g.horizon.2⟩).meet hd.box)
  let t := num 1 - unit.meet D'.box
  have hr : (pt t.h).Range S := by
    have h₁ : 0 ≤ t.h := val_nonneg.mp ((sub_nonneg.mpr g.horizon.2).trans ht.2)
    exact ⟨h₁, show 1*S + -(max 0 D'.box.l) ≤ S by omega⟩
  have hlow := (encF_has hp (pt_has t.h) rp hr).sub (pt_has t.h)
  have hl := F_sub_mono P (1-D P X B) g.mass.1.le (sub_nonneg.mpr g.horizon.2) ht.2
  have h₁ := (unit_has ⟨sub_nonneg.mpr (min_le_left X B),
    (sub_le_self _ (le_min g.sure.1.le hb)).trans g.sure_le⟩).meet hi.box
  have h₂ := (unit_has ⟨sub_nonneg.mpr g.horizon.1,
    (sub_le_self _ hu).trans g.horizon.2⟩).meet he.box
  have eq : X-min X B + (D P X B-max X B) = D P X B-B := by linarith [minmax_eq X B]
  have ih := h₁.add h₂
  rw [eq] at ih
  have hh := (unit_has ⟨sub_nonneg.mpr g.B_le, (sub_le_self _ hb).trans g.horizon.2⟩).meet ih
  have upper := ht.mul ((hp.posExp hh rp (meet_range' _)).sub one_has)
  have hm := w.tail_mass g
  exact ⟨hlow.1.trans (hl.trans hm.1), hm.2.trans upper.2⟩

theorem panel_product (g : Domain P X B) (w : Weight P X B W)
    {a b : ℝ} (ha : B ≤ a) (hab : a ≤ b) (hb : b ≤ D P X B)
    {f : ℝ → ℝ} (hf : Continuous f)
    {i j : I} (hi : i.Has (mass W a b)) (hj : ∀ x ∈ Set.Icc a b, j.Has (f x)) :
    (i*j).Has (∫ x in a..b, (W x-1)*f x) := by
  have h := w.correction g (g.stream.1.le.trans ha) hab (hb.trans g.horizon.2)
  have h' : IntervalIntegrable (fun x ↦ (W x-1)*f x) volume a b :=
    h.mul_continuousOn hf.continuousOn
  have hpos (x : ℝ) (hx : x ∈ Set.Ioo a b) : 0 ≤ W x-1 :=
    sub_nonneg.mpr (w.middle x ⟨ha.trans_lt hx.1,hx.2.le.trans hb⟩).1
  have hl := integral_mono_on_of_le_Ioo hab (h.mul_const (val j.l)) h'
    (fun x hx ↦ mul_le_mul_of_nonneg_left (hj x ⟨hx.1.le,hx.2.le⟩).1 (hpos x hx))
  have hu := integral_mono_on_of_le_Ioo hab h' (h.mul_const (val j.h))
    (fun x hx ↦ mul_le_mul_of_nonneg_left (hj x ⟨hx.1.le,hx.2.le⟩).2 (hpos x hx))
  rw [integral_mul_const] at hl hu
  let y := ∫ x in a..b, (W x-1)*f x
  change mass W a b * val j.l ≤ y at hl
  change y ≤ mass W a b * val j.h at hu
  have h0 : 0 ≤ mass W a b := (w.middle_mass g ha hab hb).1
  rcases h0.eq_or_lt with he | hm
  · have eq : y = mass W a b * f a := by rw [← he] at hl hu ⊢; linarith
    change (i*j).Has y
    rw [eq]
    exact hi.mul (hj _ ⟨le_rfl,hab⟩)
  · have hm' : j.Has (y / mass W a b) := by
      rw [mul_comm] at hl hu
      exact ⟨(le_div_iff₀ hm).mpr hl, (div_le_iff₀ hm).mpr hu⟩
    simpa only [mul_div_cancel₀ _ hm.ne'] using hi.mul hm'

theorem panel_has (g : Domain P X B) (w : Weight P X B W)
    (hp : pi.Has P) (rp : pi.Range (4*S)) (hp' : p.Has r P)
    (hu : u.Has r (max X B)) (hprice : price.Has r (SignCert.F P X))
    (hv : v'.Has r (v P X B)) {id width : I}
    (hi : id.Has (max X B-B)) {h : ℝ} (hw : width.Has h) (hh : 0 ≤ h)
    (n : ℕ) (hn : max X B + h * (n+1 : ℝ) ≤ D P X B) :
    (panel d pi id width p u price v' n).Has
      (∫ x in max X B + h*n..max X B + h*(n+1 : ℝ), d.coeffs.middle P X B W x) := by
  let a := max X B + h*n
  let c := max X B + h*(n+1 : ℝ)
  have ha : B ≤ a := (le_max_right _ _).trans (le_add_of_nonneg_right (by positivity))
  have hc : c-a = h := by unfold c a; ring
  have hac : a ≤ c := sub_nonneg.mp (hh.trans hc.ge)
  have hy : (⟨(n : ℤ)*S, (n+1 : ℤ)*S⟩ : I).Has (n+1 : ℝ) := by
    have e := num_has (n : ℤ)
    have e' := num_has (n+1 : ℤ)
    push_cast at e e'
    exact ⟨e.1.trans (by linarith), e'.2⟩
  have hn' := num_has (n : ℤ)
  push_cast at hn'
  have hi₁ := hi.add (hw.mul hn')
  have hi₂ := hi.add (hw.mul hy)
  rw [show max X B-B+h*n = a-B by unfold a; ring] at hi₁
  rw [show max X B-B+h*(n+1 : ℝ) = c-B by unfold c; ring] at hi₂
  have hc1 := hn.trans g.horizon.2
  have hi₁' := (unit_has ⟨sub_nonneg.mpr ha,
    (sub_le_self _ g.stream.1.le).trans (hac.trans hc1)⟩).meet hi₁
  have hi₂' := (unit_has ⟨sub_nonneg.mpr (ha.trans hac),
    (sub_le_self _ g.stream.1.le).trans hc1⟩).meet hi₂
  have hupper := hw.mul ((half_has.mul ((hp.posExp hi₂' rp (meet_range' _)).add
    (hp.posExp hi₁' rp (meet_range' _)))).sub one_has)
  have hm := w.middle_mass g ha hac hn
  rw [hc, add_comm (exp (P*(a-B)))] at hm
  have hmass := bound_zero hupper hm
  apply panel_product g w ha hac hn d.coeffs.cont_decline hmass
  intro x hx
  have hxt : x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨g.stream.1.le.trans (ha.trans hx.1), hx.2.trans hc1⟩
  have hxi : (width * (⟨(n : ℤ)*S, (n+1 : ℤ)*S⟩ : I)).Has (x-max X B) := by
    by_cases hz : h = 0
    · have e : x-max X B = h*(n+1 : ℝ) := by
        unfold a c at hx
        rw [hz] at hx ⊢
        linarith [hx.1,hx.2]
      rw [e]
      exact hw.mul hy
    have hpos := lt_of_le_of_ne hh (Ne.symm hz)
    have hm' : (⟨(n : ℤ)*S, (n+1 : ℤ)*S⟩ : I).Has ((x-max X B)/h) := by
      unfold a c at hx
      refine ⟨hn'.1.trans ((le_div_iff₀ hpos).mpr ?_), ((div_le_iff₀ hpos).mpr ?_).trans hy.2⟩
      · linarith [hx.1]
      · linarith [hx.2]
    simpa only [mul_div_cancel₀ _ hz] using hw.mul hm'
  have xx := hu.add (I.Has.const (r := r) hxi)
  rw [add_sub_cancel] at xx
  exact decline_has d g hp' hprice hv xx hxt

theorem panels_has (g : Domain P X B) (w : Weight P X B W)
    (hp : pi.Has P) (rp : pi.Range (4*S)) (hp' : p.Has r P)
    (hu : u.Has r (max X B)) (hprice : price.Has r (SignCert.F P X))
    (hv : v'.Has r (v P X B)) {id ex : I}
    (hi : id.Has (X-min X B)) (he : ex.Has (D P X B-max X B)) (hl : 0 ≤ ex.l)
    {cuts : ℕ} (hn : 0 < cuts) :
    (total (panel d pi id (ex / num cuts) p u price v') cuts).Has
      (∫ x in max X B..D P X B, d.coeffs.middle P X B W x) := by
  let f := panel d pi id (ex / num cuts) p u price v'
  let a := max X B
  let h := (D P X B - a) / cuts
  have hc : (0 : ℝ) < cuts := by positivity
  have hd : 0 < (num cuts).l :=
    mul_pos (by exact_mod_cast hn : (0 : ℤ) < cuts) (by decide : 0 < S)
  have hw : (ex / num cuts).Has h := by
    simpa using he.div (num_has cuts) hl hd
  have hh : 0 ≤ h := div_nonneg (sub_nonneg.mpr g.horizon.1) hc.le
  have ha := g.stream.1.le.trans (le_max_right X B)
  have heq : a + h * cuts = D P X B := by
    unfold h
    rw [div_mul_cancel₀ _ hc.ne', add_sub_cancel]
  have hb (n : ℕ) (h' : n ≤ cuts) : a + h*n ≤ D P X B := by
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h') hh)).trans_eq heq
  have hh' : id.Has (max X B-B) := by rw [max_comm, minmax_eq, min_comm]; exact hi
  have ii := d.coeffs.middle_int w g
  have sub (n : ℕ) (h' : n ≤ cuts) : (total f n).Has
      (∫ x in a..a+h*n, d.coeffs.middle P X B W x) := by
    induction n with
    | zero => simpa [total] using zero_has
    | succ n ih =>
      have h₁ := hb n (by omega)
      have h₂ := hb (n+1) h'
      have ha' : a ≤ a+h*n := le_add_of_nonneg_right (by positivity)
      have he' : a+h*n ≤ a+h*((n+1 : ℕ) : ℝ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (by simp) hh)
      have i := subint ii ha ha' (h₁.trans g.horizon.2)
      have i' := subint ii (ha.trans ha') he' (h₂.trans g.horizon.2)
      rw [← integral_add_adjacent_intervals i i', total, Nat.cast_succ]
      rw [Nat.cast_succ] at h₂
      exact (ih (by omega)).add (panel_has d g w hp rp hp' hu hprice hv hh' hw hh n h₂)
  have res := sub cuts le_rfl
  rw [heq] at res
  exact res

end ProphetSeparation.SignCert.Checker

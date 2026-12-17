module

public import ProphetSeparation.SignCert.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine arithmetic with shared coordinates

The witnesses for the coefficients may change, while all operations in an ordered box
use the same three coordinates.
-/

@[expose] public section
noncomputable section
namespace ProphetSeparation.SignCert.Checker

/-- Coordinates of one parameter point in the normalized box. -/
structure Coord where
  p : ℝ
  a : ℝ
  b : ℝ
  hp : |p| ≤ 1
  ha : |a| ≤ 1
  hb : |b| ≤ 1

def Coord.lin (r : Coord) (p a b : ℝ) := p*r.p + a*r.a + b*r.b

/-- The affine form can represent x with coefficients in its intervals. -/
def A.Has (u : A) (r : Coord) (x : ℝ) : Prop :=
  ∃ c p a b, u.c.Has c ∧ u.p.Has p ∧ u.a.Has a ∧ u.b.Has b ∧ x = c + r.lin p a b

variable {u v : A} {i : I} {x y : ℝ} {r : Coord}

theorem I.Has.const (h : i.Has x) : (Checker.const i).Has r x :=
  ⟨x, 0, 0, 0, h, zero_has, zero_has, zero_has, by simp [Coord.lin]⟩

theorem has_one : one.Has r 1 := one_has.const
theorem has_zero : zero.Has r 0 := zero_has.const

theorem A.Has.add (h : u.Has r x) (g : v.Has r y) : (u+v).Has r (x+y) := by
  obtain ⟨c,p,a,b,hc,hp,ha,hb,rfl⟩ := h
  obtain ⟨d,q,t,w,hd,hq,ht,hw,rfl⟩ := g
  exact ⟨_, _, _, _, hc.add hd, hp.add hq, ha.add ht, hb.add hw, by unfold Coord.lin; ring⟩

theorem A.Has.neg (h : u.Has r x) : (-u).Has r (-x) := by
  obtain ⟨c,p,a,b,hc,hp,ha,hb,rfl⟩ := h
  exact ⟨_, _, _, _, hc.neg, hp.neg, ha.neg, hb.neg, by unfold Coord.lin; ring⟩

theorem A.Has.sub (h : u.Has r x) (g : v.Has r y) : (u-v).Has r (x-y) := by
  rw [sub_eq_add_neg x]
  exact h.add g.neg

theorem I.Has.scale (h : i.Has x) (g : u.Has r y) : (Checker.scale i u).Has r (x*y) := by
  obtain ⟨c,p,a,b,hc,hp,ha,hb,rfl⟩ := g
  exact ⟨_, _, _, _, h.mul hc, h.mul hp, h.mul ha, h.mul hb, by unfold Coord.lin; ring⟩

theorem A.dev_has {p a b : ℝ} (hp : u.p.Has p) (ha : u.a.Has a) (hb : u.b.Has b) :
    u.dev.Has (r.lin p a b) := by
  have f {i : I} {x y : ℝ} (h : i.Has x) (hy : |y| ≤ 1) : |x*y| ≤ val i.rad := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans h.radius
  have e := (abs_add_le (p*r.p + a*r.a) (b*r.b)).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (f hp r.hp) (f ha r.ha))) (f hb r.hb))
  simpa only [I.Has, A.dev, Coord.lin, val_neg, val_add] using abs_le.mp e

theorem A.Has.box (h : u.Has r x) : u.box.Has x := by
  obtain ⟨c,p,a,b,hc,hp,ha,hb,rfl⟩ := h
  exact hc.add (A.dev_has hp ha hb)

theorem A.Has.mul (h : u.Has r x) (g : v.Has r y) : (u*v).Has r (x*y) := by
  obtain ⟨c,p,a,b,hc,hp,ha,hb,rfl⟩ := h
  obtain ⟨d,q,t,w,hd,hq,ht,hw,rfl⟩ := g
  have h₁ := A.dev_has (r := r) hp ha hb
  have h₂ := A.dev_has (r := r) hq ht hw
  exact ⟨_, _, _, _, (hc.mul hd).add (h₁.mul h₂), (hp.mul hd).add (hq.mul hc),
    (ha.mul hd).add (ht.mul hc), (hb.mul hd).add (hw.mul hc), by unfold Coord.lin; ring⟩

theorem A.Has.clip (h : u.Has r x) (g : i.Has x) : (Checker.clip u i).Has r x := by
  unfold Checker.clip
  dsimp only
  split
  · exact (h.box.meet g).const
  · exact h

theorem A.Has.minimum (h : u.Has r x) (g : v.Has r y) :
    (Checker.minimum u v).Has r (min x y) := by
  have e := (h.sub g).box
  unfold Checker.minimum
  dsimp only
  split
  · next hl =>
      have hx := (val_nonneg.mpr hl).trans e.1
      rw [min_eq_right (sub_nonneg.mp hx)]
      exact g
  · split
    · next hh =>
        have hx := e.2.trans (show val (u-v).box.h ≤ 0 by simpa using val_le.mpr hh)
        rw [min_eq_left (sub_nonpos.mp hx)]
        exact h
    · have eq : min x y = 1/2 * (x+y) - 1/2 * |x-y| := by
        rcases le_total x y with he | he
        · rw [min_eq_left he, abs_of_nonpos (sub_nonpos.mpr he)]
          ring
        · rw [min_eq_right he, abs_of_nonneg (sub_nonneg.mpr he)]
          ring
      rw [eq]
      exact (half_has.scale (h.add g)).sub (half_has.mul e.absolute).const

theorem coordinates {pi ai bi : I} {P A B : ℝ} (hp : pi.Has P) (ha : ai.Has A) (hb : bi.Has B) :
    ∃ r : Coord,
      (⟨pi.ctr, pt (pi.h-pi.mid), pt 0, pt 0⟩ : Checker.A).Has r P ∧
      (⟨ai.ctr, pt 0, pt (ai.h-ai.mid), pt 0⟩ : Checker.A).Has r A ∧
      (⟨bi.ctr, pt 0, pt 0, pt (bi.h-bi.mid)⟩ : Checker.A).Has r B := by
  obtain ⟨p,hp',ep⟩ := hp.coord
  obtain ⟨a,ha',ea⟩ := ha.coord
  obtain ⟨b,hb',eb⟩ := hb.coord
  exact ⟨⟨p,a,b,hp',ha',hb'⟩,
    ⟨_, _, _, _, pt_has _, pt_has _, zero_has, zero_has, by simpa [Coord.lin] using ep⟩,
    ⟨_, _, _, _, pt_has _, zero_has, pt_has _, zero_has, by simpa [Coord.lin] using ea⟩,
    ⟨_, _, _, _, pt_has _, zero_has, zero_has, pt_has _, by simpa [Coord.lin] using eb⟩⟩

end ProphetSeparation.SignCert.Checker

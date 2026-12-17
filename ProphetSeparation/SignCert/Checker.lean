module

/-!
# Dyadic depletion checker

All integer endpoints are in units of 2⁻⁴⁶. A `.prune` node tests the price constraints
on the entire box. A `.leaf` node checks each feasible ordering of the two horizons
separately.
-/

@[expose] public section
namespace ProphetSeparation.SignCert.Checker

/-- Scale of the fixed-point arithmetic. -/
def S : Int := 70368744177664

/-- Closed interval in ticks. -/
structure I where
  l : Int
  h : Int

def pt (n : Int) : I := ⟨n, n⟩
def num (n : Int) : I := pt (n * S)
def unit : I := ⟨0, S⟩
def half : I := pt 35184372088832
def I.mid (a : I) := a.l + (a.h - a.l) / 2
def I.ctr (a : I) := pt a.mid
def I.rad (a : I) := max (-a.l) a.h
def I.meet (a b : I) : I := ⟨max a.l b.l, min a.h b.h⟩

instance : Add I := ⟨fun a b ↦ ⟨a.l + b.l, a.h + b.h⟩⟩
instance : Neg I := ⟨fun a ↦ ⟨-a.h, -a.l⟩⟩
instance : Sub I := ⟨fun a b ↦ a + -b⟩
instance : Mul I := ⟨fun a b ↦
  let s := a.l * b.l
  let t := a.l * b.h
  let u := a.h * b.l
  let v := a.h * b.h
  ⟨min (min s t) (min u v) / S, (max (max s t) (max u v) + S - 1) / S⟩⟩
instance : Div I := ⟨fun a b ↦ ⟨a.l * S / b.h, (a.h * S + b.l - 1) / b.l⟩⟩

/-- Directed rounding of the normalized moment recurrence at a nonnegative argument.
Rounding the product and then dividing by a positive integer in the same direction
is equivalent to rounding once. -/
def normMoment (s : Nat) (up : Bool) : Nat → Nat → Nat
  | 0, _ => if up then 140737488355328 else 70368744177664
  | n+1, j =>
    let den := 70368744177664 * (j+1)
    let t := normMoment s up n (j+1) * s
    70368744177664 + (if up then t + den - 1 else t) / den

def h (s : Int) (j : Nat) : I :=
  ⟨normMoment s.toNat false (16-j) j, normMoment s.toNat true (16-j) j⟩
def negExp (s : Int) := num 1 / h s 0
def encPhi (s : Int) (j : Nat) := h s (j+1) / (num (j+1) * h s 0)
def posExp (t : I) := num 1 / (⟨(negExp t.h).l, (negExp t.l).h⟩ : I)

def encF (p x : I) : I :=
  let y := pt x.l
  let z := pt x.h
  ⟨(y * encPhi (pt p.h * y).h 0).l, (z * encPhi (pt p.l * z).l 0).h⟩

/-- Constant and three linear coefficients with interval uncertainty. -/
structure A where
  c : I
  p : I
  a : I
  b : I

def const (x : I) : A := ⟨x, pt 0, pt 0, pt 0⟩
def one := const (num 1)
def zero := const (pt 0)
def A.dev (x : A) : I :=
  let r := x.p.rad + x.a.rad + x.b.rad
  ⟨-r, r⟩
def A.box (x : A) : I := x.c + x.dev
def scale (k : I) (x : A) : A := ⟨k*x.c, k*x.p, k*x.a, k*x.b⟩
instance : Add A := ⟨fun x y ↦ ⟨x.c+y.c, x.p+y.p, x.a+y.a, x.b+y.b⟩⟩
instance : Neg A := ⟨fun x ↦ ⟨-x.c, -x.p, -x.a, -x.b⟩⟩
instance : Sub A := ⟨fun x y ↦ x + -y⟩
instance : Mul A := ⟨fun x y ↦
  ⟨x.c*y.c + x.dev*y.dev, x.p*y.c + y.p*x.c, x.a*y.c + y.a*x.c, x.b*y.c + y.b*x.c⟩⟩

def clip (x : A) (b : I) : A :=
  let u := x.box
  let t := u.meet b
  if t.h - t.l < (u.h - u.l) / 2 then const t else x

def minimum (x y : A) : A :=
  let u := (x-y).box
  if u.l ≥ 0 then y else if u.h ≤ 0 then x else
    scale half (x+y) - const (half * ⟨0, u.rad⟩)

def arg (x : A) := x.box.meet ⟨0, 4*S⟩

def approx (x : A) (k : Nat) (dif : Bool) : A :=
  let t := arg x
  let r := pt (t.h - t.mid)
  let f := encPhi t.mid
  let g := fun i ↦ if dif then f i - f (i+1) else f i
  let u : Int := if dif then (k+3)*(k+4) else k+3
  const (g k) - scale (g (k+1)) (x - const t.ctr) + const ⟨0, (half*r*r/num u).h⟩

def power (x : A) : Nat → A
  | 0 => x
  | k+1 => power x k * x

inductive Mode where
  | base | integrated | tail

def moment (p x : A) (m : Mode) (k : Nat) : A :=
  let f := approx (p*x)
  match m with
  | .base => power x k * f k false
  | .integrated => power x k * x * f k true
  | .tail => power x k * (f k true + (one-x)*f (k+1) false)

def encE (x : A) : A :=
  let t := arg x
  let r := pt (t.h - t.mid)
  let y := negExp t.mid
  const y - scale y (x - const t.ctr) + const ⟨0, (half*r*r*negExp t.l).h⟩

def LR (x : A) : A :=
  let u := pt (x.box.meet ⟨0, 3*S/4⟩).h
  one + scale half x + scale (num 1 / num 3) x * x +
    const ⟨0, (u*u*u / (num 4 * (num 1-u))).h⟩

def Z (p w b : A) (first : Bool) : A :=
  let t := arg (p*w)
  let f := encPhi t.mid
  let r := pt (t.h - t.mid)
  let d := const (f 0-f 1) - scale (f 1-f 2) (p*w-const t.ctr) +
    const ⟨0, (r*r / num 24).h⟩
  if first then
    let bi := b.box.meet unit
    if bi.l < S/32 then const ⟨0, bi.h/2+1⟩ else
    let wi := w.box.meet unit
    let q := wi.ctr / bi.ctr
    let inv := num 1 / bi.ctr
    let lin := scale inv (w - scale q (b - const bi.ctr))
    let rb := unit.meet (wi / bi)
    w * clip (lin - const ((bi-bi.ctr)*inv*(rb-q))) rb * d
  else w*d

/-- An integer dual hint with a switch for inclusion of the depletion row. -/
structure Hint where
  sign : Bool
  α : Int
  β : Int

def Hint.apply (d : Hint) (x y j : A) : A :=
  scale (pt d.α) x + scale (pt d.β) y + (if d.sign then j else zero)

def loss (gap q : A) (m : Nat → A) : A :=
  gap * (m 1 - scale half (m 0)) + scale half q * (m 1 - m 2)

def decline (d : Hint) (price v : A) (m : Nat → A) : I :=
  (d.apply (-(m 0)) (price*m 0 - m 1) (loss v one m)).box

def baseline (d : Hint) (p b u l idle price pa gap v D : A) : A :=
  let sure := moment p b .base 0 - moment p l .base 0
  let acc := fun k ↦ moment p b .integrated k - moment p l .integrated k
  let dec := fun k ↦ l * moment p b .base k + moment p D .tail k - moment p u .integrated k
  d.apply (sure + idle - acc 0 - dec 0) (price * dec 0 - dec 1 - pa * acc 1)
    (loss gap pa acc + loss v one dec)

def panel (d : Hint) (pi id width : I) (p u price v : A) (i : Nat) : I :=
  let k : Int := i
  let y := width * ⟨k*S, (k+1)*S⟩
  let left := width * num k
  let upper := width * (half * (posExp (pi * (unit.meet (id+y))) +
    posExp (pi * (unit.meet (id+left)))) - num 1)
  (⟨0, upper.h⟩ : I) * decline d price v (moment p (u + const y) .base)

def total (f : Nat → I) : Nat → I
  | 0 => pt 0
  | i+1 => total f i + f i

def dual (d : Hint) (pi : I) (p a b price pa : A) (cuts : Nat) (first : Bool) : Int :=
  let u := if first then b else a
  let w := if first then a else b
  let l := if first then b-a else zero
  let idle := if first then zero else a-b
  let z := Z p w b first
  let gap := pa * moment p l .base 0 + encE (p*u) * z
  let v := moment p u .base 0 + encE (p*u) * z
  let extra := minimum (one-u) (z * LR (p*z))
  let D := u + extra
  let ex := unit.meet extra.box
  let id := unit.meet idle.box
  let r := baseline d p b u l idle price pa gap v D
  let idleCorr := if first then pt 0 else
    (⟨0, (half * id * (posExp (pi*id) - num 1)).h⟩ : I) * pt d.α
  let tail := num 1 - unit.meet D.box
  let top := posExp (pi * unit.meet (id+ex))
  let mass : I := ⟨(encF pi (pt tail.h) - pt tail.h).l, (tail * (top - num 1)).h⟩
  let tailCorr := mass * decline d price v (moment p D .base)
  let panels := total (panel d pi id (ex / num cuts) p u price v) cuts
  (r.box + idleCorr + tailCorr + panels).h

def ordered (pi ai bi : I) (cuts : Nat) (first : Bool) (d : Option Hint) : Bool :=
  let p : A := ⟨pi.ctr, pt (pi.h-pi.mid), pt 0, pt 0⟩
  let a : A := ⟨ai.ctr, pt 0, pt (ai.h-ai.mid), pt 0⟩
  let b : A := ⟨bi.ctr, pt 0, pt 0, pt (bi.h-bi.mid)⟩
  let price := moment p a .base 0
  let pa := encE (p*a)
  match d with
  | none =>
    decide ((scale (num 1000) price - scale (num 724) pa).box.l > 0) ||
    decide ((scale (num 1000) price * encE p - scale (num 38) (moment p one .base 0)).box.h < 0)
  | some h => decide (dual h pi p a b price pa cuts first < 0)

/-- Nodes include the axis, allowing either child to be checked on the closed midface. -/
inductive Tree where
  | prune
  | leaf (cuts : Nat) (left right : Option Hint)
  | splitP (left right : Tree)
  | splitA (left right : Tree)
  | splitB (left right : Tree)

def I.low (x : I) : I := ⟨x.l, x.mid⟩
def I.high (x : I) : I := ⟨x.mid, x.h⟩

def check : Tree → I → I → I → Bool
  | .prune, p, a, _ =>
    let t := p*a
    let y := num 1000 * encF p a
    decide (y.l > (num 724 * pt (negExp t.l).h).h) ||
      decide ((y * pt (negExp p.l).h).h < (num 38 * encF p (num 1)).l)
  | .leaf n l r, p, a, b =>
    decide (0 < n) &&
    (decide (b.h < a.l) ||
      ordered p ⟨a.l, min a.h b.h⟩ ⟨max b.l a.l, b.h⟩ n true l) &&
    (decide (a.h < b.l) ||
      ordered p ⟨max a.l b.l, a.h⟩ ⟨b.l, min a.h b.h⟩ n false r)
  | .splitP l r, p, a, b => check l p.low a b && check r p.high a b
  | .splitA l r, p, a, b => check l p a.low b && check r p a.high b
  | .splitB l r, p, a, b => check l p a b.low && check r p a b.high

theorem joinP (l r : Tree) (p a b : I)
    (hl : check l p.low a b = true) (hr : check r p.high a b = true) :
    check (.splitP l r) p a b = true := by
  rw [check, hl, hr]
  rfl

theorem joinA (l r : Tree) (p a b : I)
    (hl : check l p a.low b = true) (hr : check r p a.high b = true) :
    check (.splitA l r) p a b = true := by
  rw [check, hl, hr]
  rfl

theorem joinB (l r : Tree) (p a b : I)
    (hl : check l p a b.low = true) (hr : check r p a b.high = true) :
    check (.splitB l r) p a b = true := by
  rw [check, hl, hr]
  rfl

end ProphetSeparation.SignCert.Checker

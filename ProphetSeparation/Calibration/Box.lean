module

public import ProphetSeparation.Calibration.Column
public import ProphetSeparation.Calibration.Formula

/-!
# Signed fixed-point intervals

The lower endpoint rounds down and the upper endpoint rounds up.
An invalid reciprocal propagates an unset flag so its descendants
cannot discharge an endpoint test.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

structure Box where
  lo : Int
  hi : Int
  ok : Bool := true

namespace Box

def point (x : Int) : Box := ⟨x, x, true⟩

def span (l h : Nat) : Box := ⟨l, h, true⟩

def hull (a b : Box) : Box := ⟨min a.lo b.lo, max a.hi b.hi, a.ok && b.ok⟩

instance (n : Nat) : OfNat Box n := ⟨point (n * scale : Nat)⟩

instance : Add Box :=
  ⟨fun a b ↦ ⟨a.lo + b.lo, a.hi + b.hi, a.ok && b.ok⟩⟩

instance : Neg Box := ⟨fun a ↦ ⟨-a.hi, -a.lo, a.ok⟩⟩

instance : Sub Box := ⟨fun a b ↦ a + -b⟩

def low (a b c d : Int) := min (min a b) (min c d)
def high (a b c d : Int) := max (max a b) (max c d)

instance : Mul Box :=
  ⟨fun a b ↦
    let ll := a.lo * b.lo
    let lh := a.lo * b.hi
    let hl := a.hi * b.lo
    let hh := a.hi * b.hi
    ⟨low ll lh hl hh / scale, -(-high ll lh hl hh / scale), a.ok && b.ok⟩⟩

def recip (a : Box) : Box :=
  let sq := (scale : Int) * scale
  ⟨sq / a.hi, -(-sq / a.lo), a.ok && decide (0 < a.lo)⟩

instance : Div Box := ⟨fun a b ↦ a * b.recip⟩

end Box

end ProphetSeparation.Calibration.Grid

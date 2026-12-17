module

public import ProphetSeparation.Upper.Index
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower bounds for blocks of adaptive decisions

The first coordinate is the value with only competitors left. The second
is the value with the sure offer pending, multiplied by the number of
possible sure slots and a time increment. The third is that same slot
count times the increment. In these coordinates a fixed pair of
acceptance thresholds and a fixed decision on the sure offer give an
affine lower bound with nonnegative coefficients.

`Valid.seq` composes these bounds with downward rounding. `Valid.jump`
repeats a decision block by binary powering.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Conflict

open Upper

/-- Integer scale used for all transition coefficients. -/
def scale : ℕ := 10^24

/-- Interpret a nonnegative fixed-point number. -/
def val (n : ℕ) : ℝ := unit scale n

/-- Product rounded towards zero. -/
def down (m n : ℕ) : ℕ := m * n / scale

theorem nn (m : ℕ) : 0 ≤ val m := by
  unfold val unit
  positivity

theorem val_add (m n : ℕ) : val (m + n) = val m + val n := by
  exact unit_add _ _ _

theorem val_down (m n : ℕ) : val (down m n) ≤ val m * val n := by
  have hs : 0 < scale := by decide
  have hn := Nat.div_mul_le_self (m * n) scale
  unfold val unit down
  field_simp
  exact_mod_cast hn

/-- Sparse affine transition on the two values and the slot count.
It maps `(u,y,x)` to `(f u + g, a u + b y + c x + d, x + t)`. -/
structure Block where
  f : ℕ
  g : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  t : ℕ

/-- Apply the block to the value without the sure offer. -/
def Block.plain (B : Block) (u : ℝ) : ℝ := val B.f * u + val B.g

/-- Apply the block to the scaled value with the sure offer pending. -/
def Block.pending (B : Block) (u y x : ℝ) : ℝ :=
  val B.a * u + val B.b * y + val B.c * x + val B.d

/-- Perform `A` followed by `B`, rounding down each product. -/
def Block.seq (A B : Block) : Block where
  f := down B.f A.f
  g := down B.f A.g + B.g
  a := down B.a A.f + down B.b A.a
  b := down B.b A.b
  c := down B.b A.c + B.c
  d := down B.a A.g + down B.b A.d + down B.c A.t + B.d
  t := A.t + B.t

theorem Block.seq_plain (A B : Block) {u : ℝ} (hu : 0 ≤ u) :
    (A.seq B).plain u ≤ B.plain (A.plain u) := by
  simp only [seq, plain, val_add]
  rw [mul_add, ← mul_assoc, add_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (val_down _ _) hu)
    (add_le_add (val_down _ _) le_rfl)

theorem Block.seq_pending (A B : Block) {u y x : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y)
    (hx : 0 ≤ x) :
    (A.seq B).pending u y x ≤ B.pending (A.plain u) (A.pending u y x) (x + val A.t) := by
  simp only [seq, pending, plain, val_add]
  refine le_trans (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add (val_down _ _) (val_down _ _)) hu)
    (mul_le_mul_of_nonneg_right (val_down _ _) hy))
    (mul_le_mul_of_nonneg_right (add_le_add (val_down _ _) le_rfl) hx))
    (add_le_add (add_le_add (add_le_add (val_down _ _) (val_down _ _))
      (val_down _ _)) le_rfl)) ?_
  exact le_of_eq (by ring)

/-- Lower bounds for a block of `k` competitors, at any initial population. -/
def Valid (r h : ℝ) (L : Law) (B : Block) (k : ℕ) : Prop :=
  ∀ j : ℕ, B.plain (solo L j) ≤ solo L (j + k) ∧
    B.pending (solo L j) (scaled r L h j) ((j + 1 : ℝ) * h) ≤ scaled r L h (j + k) ∧
    (j + 1 : ℝ) * h + val B.t ≤ ((j + k : ℕ) + 1 : ℝ) * h

variable {r h : ℝ} {L : Law} {A B : Block} {m n : ℕ}

theorem Valid.seq (ha : Valid r h L A m) (hb : Valid r h L B n)
    (hr : 0 ≤ r) (hh : 0 ≤ h) : Valid r h L (A.seq B) (m + n) := by
  intro j
  rw [← Nat.add_assoc]
  obtain ⟨hu, hy, hx⟩ := ha j
  obtain ⟨hu', hy', hx'⟩ := hb (j + m)
  have h₀ := solo_nonneg L j
  have h₁ : 0 ≤ scaled r L h j :=
    mul_nonneg (by positivity) (live_nonneg r hr L j)
  refine ⟨(A.seq_plain B h₀).trans (le_trans ?_ hu'),
    (A.seq_pending B h₀ h₁ (by positivity)).trans (le_trans ?_ hy'), ?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left hu (nn _)) le_rfl
  · exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hu (nn _))
      (mul_le_mul_of_nonneg_left hy (nn _))) (mul_le_mul_of_nonneg_left hx (nn _))) le_rfl
  · simp only [Block.seq, val_add, ← add_assoc]
    exact le_trans (add_le_add hx le_rfl) hx'


/-- Identity transition. -/
def Block.id : Block := ⟨scale, 0, 0, scale, 0, 0, 0⟩

/-- Binary powering with a supplied bound on the number of bits. -/
def Block.jump (B : Block) : ℕ → ℕ → Block
  | 0, _ => .id
  | bits + 1, k =>
    let C := B.jump bits (k / 2)
    let D := C.seq C
    if k % 2 = 0 then D else D.seq B

theorem valid_id : Valid r h L Block.id 0 := by
  intro j
  norm_num [Block.id, Block.plain, Block.pending, val, unit, scale]

/-- Repeating any valid single-step transition produces a lower bound for
the corresponding number of competitors. -/
theorem Valid.jump (hb : Valid r h L B 1) (hr : 0 ≤ r) (hh : 0 ≤ h)
    {bits : ℕ} (hn : n < 2^bits) : Valid r h L (B.jump bits n) n := by
  induction bits generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    exact valid_id
  | succ bits ih =>
    rw [pow_succ] at hn
    have h₁ := ih (n := n / 2) (by omega)
    have h₂ := h₁.seq h₁ hr hh
    simp only [Block.jump]
    split
    · simpa only [show n / 2 + n / 2 = n by omega] using h₂
    · simpa only [show n / 2 + n / 2 + 1 = n by omega] using h₂.seq hb hr hh

/-- The first coefficient also certifies a rounded survival probability. -/
theorem Block.jump_le (B : Block) {bits : ℕ} (hn : n < 2^bits) :
    val (B.jump bits n).f ≤ val B.f ^ n := by
  induction bits generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    norm_num [jump, id, val, unit, scale]
  | succ bits ih =>
    rw [pow_succ] at hn
    have h₁ := ih (n := n / 2) (by omega)
    let C := B.jump bits (n / 2)
    have h₂ : val (C.seq C).f ≤ val B.f ^ (n / 2 + n / 2) := by
      rw [pow_add]
      exact (val_down _ _).trans (mul_self_le_mul_self (nn _) h₁)
    simp only [jump]
    split
    · simpa only [show n / 2 + n / 2 = n by omega] using h₂
    · have h₃ : val ((C.seq C).seq B).f ≤ val B.f ^ (n / 2 + n / 2 + 1) := by
        rw [pow_succ']
        exact (val_down _ _).trans (mul_le_mul_of_nonneg_left h₂ (nn _))
      simpa only [show n / 2 + n / 2 + 1 = n by omega] using h₃

end ProphetSeparation.Conflict

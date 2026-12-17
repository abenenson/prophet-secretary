module

public import ProphetSeparation.Online.Scan
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace ProphetSeparation.Online
open Finset

/-- Uniform bit budget for the grouped phase policy. The three terms
encode the exercise mode, the exact bucket sizes, and modular records.
The budget depends on the accuracy alone. -/
def polyBits (ε : ℝ) : ℕ :=
  let η := ε/100
  let ℓ := Nat.clog 2 ⌈(1/η)^16⌉₊
  let T := 200*(ℓ+1)
  let τ := η^2/(10^6*((ℓ:ℝ)+12))
  let p := 2+(8+10*⌈2/η⌉₊)*Nat.clog 2 ⌈1/η⌉₊
  let R := ⌈72*(T:ℝ)*ℓ*(ℓ+1)/τ⌉₊
  let G := ⌈4*(3+2*(p:ℝ))*(ℓ+1)/τ⌉₊+2
  let u := 2+2*ℓ*Nat.clog 2 G
  let v := p+Nat.clog 2 (R+2)
  let d := 2*ℓ*p
  let w := Nat.clog 2 (4*R+2*T+2)
  Nat.clog 2 (p+3) + d*v + (8*R*u+d*(2*(2*T+1)*v+1))*w

namespace Phase

def depth (η : ℝ) := Nat.clog 2 ⌈(1/η)^16⌉₊
def tests (η : ℝ) := 200*(depth η+1)
def tolerance (η : ℝ) := η^2 / (10^6*((depth η:ℝ)+12))
def phaseLimit (η : ℝ) := 2+(8+10*⌈2/η⌉₊)*Nat.clog 2 ⌈1/η⌉₊
def massLimit (η : ℝ) := ⌈72*(tests η:ℝ)*depth η*(depth η+1)/tolerance η⌉₊
def alphabet (η : ℝ) := ⌈4*(3+2*(phaseLimit η:ℝ))*(depth η+1)/tolerance η⌉₊+2

def unitBits (η : ℝ) := 2+2*depth η*Nat.clog 2 (alphabet η)
def nameBits (η : ℝ) := phaseLimit η+Nat.clog 2 (massLimit η+2)
def slots (η : ℝ) := 2*depth η*phaseLimit η
def digitBits (η : ℝ) := Nat.clog 2 (4*massLimit η+2*tests η+2)
def recordBits (η : ℝ) :=
  slots η*nameBits η + (8*massLimit η*unitBits η +
    slots η*(2*(2*tests η+1)*nameBits η+1))*digitBits η

theorem bits_eq (ε : ℝ) :
    polyBits ε = Nat.clog 2 (phaseLimit (ε/100)+3) + recordBits (ε/100) := by
  unfold polyBits
  rw [add_assoc]; rfl

namespace Growth
open Real

variable {X L : ℝ}

theorem half_log_two : 1/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [log_div (by norm_num) (by norm_num),log_one] at h
  linarith

theorem clog (hx : 1 ≤ X) (hl : L = 1+log X) (m : ℕ)
    (hm : (m:ℝ) ≤ 2^200 * X^16 * L^16) : (Nat.clog 2 m : ℝ) ≤ 1000*L := by
  have hL : 1 ≤ L := by linarith [log_nonneg hx]
  have hx' : 0 < X := by linarith
  have hL' : 0 < L := by linarith
  by_cases h : 1 < m
  · have ha : (2:ℝ)^(Nat.clog 2 m).pred < (m:ℝ) := by
      exact_mod_cast Nat.pow_pred_clog_lt_self 2 h
    have hb := log_le_log (by positivity) (ha.le.trans hm)
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow,log_pow] at hb
    have hc : ((Nat.clog 2 m).pred:ℝ) = (Nat.clog 2 m:ℝ)-1 := by
      rw [Nat.pred_eq_sub_one,Nat.cast_sub (Nat.clog_pos (by decide) h),Nat.cast_one]
    have hd := mul_le_mul_of_nonneg_left half_log_two
      (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 m).pred)
    rw [hc] at hd hb
    push_cast at hb
    linarith only [hb,hd,hl,hL,log_le_sub_one_of_pos hL',log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  · have h0 : Nat.clog 2 m ≤ 0 := Nat.clog_le_of_le_pow (by simp; omega)
    rw [Nat.eq_zero_of_le_zero h0,Nat.cast_zero]
    positivity

theorem expand (hx : 1 ≤ X) (hL : 1 ≤ L) {a b : ℕ} (ha : a ≤ 16) (hb : b ≤ 16)
    {z : ℝ} (h : z ≤ 10^50*X^a*L^b) :
    z ≤ 2^200*X^16*L^16 := by
  have hp := zero_le_one.trans hx
  have hq := zero_le_one.trans hL
  refine h.trans ?_
  gcongr
  norm_num


theorem ceil_bound {x a : ℝ} (hx : 0 ≤ x) (ha : 1 ≤ a) (h : x ≤ a) :
    (⌈x⌉₊:ℝ) ≤ 2*a := by linarith [Nat.ceil_lt_add_one hx]

variable {η : ℝ}

/-- Elementary majorants in terms of inverse accuracy X and L = 1+log X. -/
structure Limits (η X L : ℝ) : Prop where
  phase : (phaseLimit η:ℝ) ≤ 10^7*X*L
  mass : (massLimit η:ℝ) ≤ 10^30*X^2*L^4
  test : (tests η:ℝ) ≤ 10^6*L
  unit : (unitBits η:ℝ) ≤ 10^7*L^2
  name : (nameBits η:ℝ) ≤ 10^8*X*L
  slot : (slots η:ℝ) ≤ 10^11*X*L^2
  digit : (digitBits η:ℝ) ≤ 1000*L

set_option maxHeartbeats 800000 in
theorem limits (hx : 1 ≤ X) (hl : L = 1+log X) (hη : 0 < η) (h : 1/η = 100*X) :
    Limits η X L := by
  have hL : 1 ≤ L := by linarith [log_nonneg hx]
  have hp := zero_lt_one.trans_le hx
  have hq := zero_lt_one.trans_le hL
  have hx1 : 1 ≤ 100*X := by linarith
  have hlx := one_le_mul_of_one_le_of_one_le hx hL
  have hx2 := one_le_pow₀ (n := 2) hx
  have ht : (depth η:ℝ) ≤ 1000*L := by
    refine clog hx hl _ (expand hx hL (le_refl 16) (Nat.zero_le _) ?_)
    rw [h,pow_zero,mul_one]
    have ht := ceil_bound (by positivity) (one_le_pow₀ (n := 16) hx1) le_rfl
    rw [mul_pow] at ht ⊢
    linarith only [ht,pow_nonneg hp.le 16]
  have hd : (Nat.clog 2 ⌈1/η⌉₊:ℝ) ≤ 1000*L := by
    refine clog hx hl _ (expand hx hL (by decide : 1 ≤ 16) (Nat.zero_le _) ?_)
    rw [h,pow_zero,pow_one,mul_one]
    linarith only [hp,ceil_bound (by positivity) hx1 le_rfl]
  have hj : (⌈2/η⌉₊:ℝ) ≤ 400*X := by
    have hh : 2/η = 200*X := by rw [show 2/η = 2*(1/η) by ring,h]; ring
    rw [hh]
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 200*X)]
  have hphase : (phaseLimit η:ℝ) ≤ 10^7*X*L := by
    unfold phaseLimit
    push_cast
    have hh := mul_le_mul (show 8+10*(⌈2/η⌉₊:ℝ) ≤ 5000*X by linarith) hd
      (by positivity) (by positivity)
    linarith only [hh,hlx]
  have htest : (tests η:ℝ) ≤ 10^6*L := by unfold tests; push_cast; linarith
  have hℓ : (depth η:ℝ)+1 ≤ 2000*L := by linarith
  have htau : (tolerance η)⁻¹ ≤ 10^14*X^2*L := by
    have he : (tolerance η)⁻¹ = 10^10*X^2*((depth η:ℝ)+12) := by
      unfold tolerance
      rw [inv_div,div_eq_mul_inv,← inv_pow,← one_div η,h]
      ring
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left
      (show (depth η:ℝ)+12 ≤ 10000*L by linarith) (sq_nonneg X)]
  have hmass : (massLimit η:ℝ) ≤ 10^30*X^2*L^4 := by
    unfold massLimit
    rw [div_eq_mul_inv]
    have hpos : 0 < tolerance η := by unfold tolerance; positivity
    have h₁ : 72*(tests η:ℝ)*depth η*(depth η+1)*(tolerance η)⁻¹ ≤
        72*(10^6*L)*(1000*L)*(2000*L)*(10^14*X^2*L) := by gcongr
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    linarith only [h₁,one_le_mul_of_one_le_of_one_le hx2 (one_le_pow₀ (n := 4) hL)]
  have hgrid : (alphabet η:ℝ) ≤ 10^27*X^3*L^3 := by
    unfold alphabet
    rw [div_eq_mul_inv,Nat.cast_add,Nat.cast_ofNat]
    have hpos : 0 < tolerance η := by unfold tolerance; positivity
    have hB : 3+2*(phaseLimit η:ℝ) ≤ 10^8*X*L := by linarith only [hphase,hlx]
    have h₁ : 4*(3+2*(phaseLimit η:ℝ))*(depth η+1)*(tolerance η)⁻¹ ≤
        4*(10^8*X*L)*(2000*L)*(10^14*X^2*L) := by gcongr
    refine (add_le_add_left (Nat.ceil_lt_add_one (by positivity)).le _).trans ?_
    linarith only [h₁,one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (n := 3) hx) (one_le_pow₀ (n := 3) hL)]
  refine ⟨hphase,hmass,htest,?_,?_,?_,?_⟩
  · have hc := clog hx hl (alphabet η) (expand hx hL (by decide : 3 ≤ 16)
      (by decide : 3 ≤ 16) (hgrid.trans (by gcongr <;> norm_num)))
    unfold unitBits
    push_cast
    linarith only [mul_le_mul ht hc (by positivity) (by positivity),one_le_pow₀ (n := 2) hL]
  · have hc : (Nat.clog 2 (massLimit η + 2):ℝ) ≤ 1000*L := by
      refine clog hx hl _ (expand hx hL (by decide : 2 ≤ 16) (by decide : 4 ≤ 16) ?_)
      push_cast
      linarith only [hmass,one_le_mul_of_one_le_of_one_le hx2 (one_le_pow₀ (n := 4) hL)]
    unfold nameBits
    rw [Nat.cast_add]
    linarith only [hc,hphase,le_mul_of_one_le_left hq.le hx,hq]
  · unfold slots
    push_cast
    linarith only [mul_le_mul ht hphase (by positivity) (by positivity),
      show 0 ≤ X*L^2 by positivity]
  · refine clog hx hl _ (expand hx hL (by decide : 2 ≤ 16) (by decide : 4 ≤ 16) ?_)
    push_cast
    have ht' : L ≤ X^2*L^4 := (pow_one L).symm.le.trans <| (pow_le_pow_right₀ hL
      (by decide : 1 ≤ 4)).trans (le_mul_of_one_le_left (by positivity) hx2)
    linarith only [hmass,htest,ht',hL]


set_option maxHeartbeats 600000 in
theorem combine (hx : 1 ≤ X) (hl : L = 1+log X) (a : Limits η X L) :
    (Nat.clog 2 (phaseLimit η+3):ℝ) + recordBits η ≤ 10^44 * X^2 * L^7 := by
  have hL : 1 ≤ L := by linarith [log_nonneg hx]
  have hp := zero_lt_one.trans_le hx
  have hq := zero_lt_one.trans_le hL
  have hh : (Nat.clog 2 (phaseLimit η + 3):ℝ) ≤ 1000*L := by
    refine clog hx hl _ (expand hx hL (by decide : 1 ≤ 16) (by decide : 1 ≤ 16) ?_)
    push_cast
    linarith only [a.phase,one_le_mul_of_one_le_of_one_le hx hL]
  have ht : 2*(2*(tests η:ℝ)+1) ≤ 10^7*L := by linarith only [a.test,hL]
  have hu : 2*(2*(tests η:ℝ)+1)*nameBits η+1 ≤ 10^16*X*L^2 := by
    linarith only [mul_le_mul ht a.name (by positivity) (by positivity),
      one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ (n := 2) hL)]
  unfold recordBits
  push_cast
  refine le_trans (b := 1000*L + (10^11*X*L^2 * (10^8*X*L) +
    (8*(10^30*X^2*L^4)*(10^7*L^2) + 10^11*X*L^2*(10^16*X*L^2))*(1000*L))) ?_ ?_
  · gcongr ?_ + (?_ * ?_ + (8*?_ * ?_ + ?_ * ?_)*?_)
    · exact a.slot
    · exact a.name
    · exact a.mass
    · exact a.unit
    · exact a.slot
    · exact a.digit
  · have h (j : ℕ) (hj : j ≤ 7) : X^2*L^j ≤ X^2*L^7 := by gcongr
    have h1 : L ≤ X^2 * L^7 :=
      ((pow_one L).symm.le.trans (pow_le_pow_right₀ hL (by decide : 1 ≤ 7))).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hx))
    linarith only [h1,h 3 (by decide),h 5 (by decide),show 0 ≤ X^2*L^7 by positivity]

end Growth
end Phase

/-- The bit bound grows at most quadratically in inverse accuracy
up to seven factors of the logarithm. -/
theorem polyBits_le {ε : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) 1) :
    (polyBits ε : ℝ) ≤ 10^44 * (1/ε)^2 * (1 + Real.log (1/ε))^7 := by
  have hp := he.1
  have hx : 1 ≤ 1/ε := (le_div_iff₀ hp).mpr (by simpa using he.2.le)
  rw [Phase.bits_eq,Nat.cast_add]
  exact Phase.Growth.combine hx rfl (Phase.Growth.limits hx rfl (by positivity) (by ring))

end ProphetSeparation.Online

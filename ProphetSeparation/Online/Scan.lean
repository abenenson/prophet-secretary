module

public import ProphetSeparation.Online.Quantile
public import ProphetSeparation.Online.Scalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace ProphetSeparation.Online
open Finset

open Flags

/-- Maximum number of designated flags, independent of the number of offers. -/
def flagLimit (r : ℕ) (ε : ℝ) : ℕ :=
  let η := ε/100
  ⌊4 * (1/η)^9 * ((1/η)^12)^min r ⌈4/η⌉₊⌋₊

/-- Either exact law counts with one count inferred from rank, or just
the counters needed by the selected flag table. -/
def bitLimit (n r : ℕ) (ε : ℝ) :=
  min ((r-1) * Nat.clog 2 (n+1)) (r * Nat.clog 2 (flagLimit r ε + 1))

namespace Scan
def levels (η : ℝ) (r : ℕ) := min r ⌈4/η⌉₊
def A (η : ℝ) (j : ℕ) := (1/η)^4 * ((1/η)^12)^j
def target (η : ℝ) (s : ℕ) := (1/η)^4 * max 1 (s:ℝ)

variable {η : ℝ} {n r : ℕ}

theorem large (h : 0 < η) (he : η ≤ 1/100) : 100 ≤ 1/η :=
  (le_div_iff₀ h).mpr (by linarith)

theorem A_base (h : 0 < η) (he : η ≤ 1/100) (j : ℕ) :
    1 ≤ (1/η)^4 ∧ (1/η)^4 ≤ A η j := by
  have hx : 1 ≤ 1/η := by linarith [large h he]
  exact ⟨one_le_pow₀ hx,le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_pow₀ hx))⟩

theorem A_ge (h : 0 < η) (he : η ≤ 1/100) (j : ℕ) : 1 ≤ A η j :=
  (A_base h he j).1.trans (A_base h he j).2

theorem jump (h : 0 < η) (he : η ≤ 1/100) (j s : ℕ)
    (hs : (s:ℝ) ≤ 4*A η j/η^5) : target η s ≤ A η (j+1) := by
  let x := 1/η
  have hx : 100 ≤ x := large h he
  have h1 : 1 ≤ x := by linarith
  have hA := A_ge h he j
  have hm : max 1 (s:ℝ) ≤ 4*A η j * x^5 := by
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ h1)
    · simpa only [x,one_div,inv_pow,div_eq_mul_inv,one_mul] using hs
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (1/η)^4)).trans ?_
  have h4 : 4 ≤ x^3 := by
    have hh := pow_le_pow_right₀ h1 (by decide : 1 ≤ 3)
    rw [pow_one] at hh
    linarith
  rw [show A η (j+1) = A η j*x^12 by rw [A,A,pow_succ _ j,mul_assoc]]
  change x^4 * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_right h4
    (mul_nonneg (zero_le_one.trans hA) (pow_nonneg (zero_le_one.trans h1) 9))]

theorem log_bound (h : 0 < η) (he : η ≤ 1/100) {j : ℕ} (hj : j ≤ levels η r) :
    Real.log (1+4*A η j) ≤ 100/η^2 := by
  let x := 1/η
  have hx : 100 ≤ x := large h he
  have h1 : 1 ≤ x := by linarith
  have hA := A_ge h he j
  have hj' : (j:ℝ) ≤ 5*x := by
    refine (Nat.cast_le.mpr (hj.trans (min_le_right _ _))).trans ?_
    have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4/η)
    rw [show (4:ℝ)/η = 4*x by unfold x; ring] at *
    linarith
  refine (Real.log_le_log (by linarith : 0 < 1+4*A η j)
    (by linarith : 1+4*A η j ≤ 5*A η j)).trans ?_
  rw [Real.log_mul (by norm_num) (by linarith), A, Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow]
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < x)
  have h5 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)
  rw [show (100:ℝ)/η^2 = 100*x^2 by unfold x; ring]
  change Real.log 5 + ((4:ℕ) * Real.log x + (j:ℝ) * ((12:ℕ) * Real.log x)) ≤ _
  push_cast
  nlinarith only [hl,h5,hx,h1,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg j),
    mul_le_mul_of_nonneg_right hj' (show 0 ≤ x by linarith),sq_nonneg (x-1)]

theorem named_budget {ε : ℝ} (hε : η = ε/100) (r : ℕ) {s : ℕ}
    (h : 0 < η) (he : η ≤ 1/100) {j : ℕ} (hj : j ≤ levels η r)
    (hs : (s:ℝ) ≤ 4*A η j/η^5) : s ≤ flagLimit r ε := by
  have hx : 1 ≤ 1/η := by linarith [large h he]
  have hA : A η j ≤ A η (levels η r) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ hx) hj) (by positivity)
  apply Nat.le_floor
  refine hs.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA
    (by norm_num : (0:ℝ) ≤ 4)) (by positivity : 0 ≤ η^5)).trans_eq ?_)
  rw [← hε,A]
  unfold levels
  ring

variable (I : Instance n)

def ready (η q : ℝ) :=
  q ≤ η*online I ∨ target η (named I η q).card ≤ hits I (q-η*online I)

theorem fail (h : 0 < η) (he : η ≤ 1/100) (ho : 0 < online I)
    {j : ℕ} {q : ℝ} (hq : 0 ≤ q) (hy : count I q ≤ A η j)
    (hm : ∀ x, 0 ≤ x → count I x ≤ A η j → q ≤ x)
    (hf : ¬ready I η q) :
    η*online I < q ∧ count I (q-η*online I) ≤ A η (j+1) ∧
      A η j < (1/η)^4 * ((named I η q).card:ℝ) := by
  unfold ready at hf
  push Not at hf
  have ha := few I h ho (gain_cap I hq (A_ge h he j) hy) hq
  have hl := (count_le I _).trans_lt hf.2
  have hu : A η j < count I (q-η*online I) :=
    lt_of_not_ge (fun hh ↦ (hm _ (sub_nonneg.mpr hf.1.le) hh).not_gt
      (sub_lt_self _ (mul_pos h ho)))
  refine ⟨hf.1,hl.le.trans (jump h he _ _ ha),?_⟩
  have hx := hu.trans hl
  unfold target at hx
  rcases max_choice (1:ℝ) ((named I η q).card:ℝ) with hx'|hx'
  · rw [hx',mul_one] at hx
    exact (hx.not_ge (A_base h he j).2).elim
  · rwa [hx'] at hx


/-- A failed price level forces a strictly larger designated set than
the entire previous level could have held. Since gains are identical
within a law class, this consumes at least one new class. -/
theorem select (h : 0 < η) (he : η ≤ 1/100) (ho : 0 < online I)
    {c : Fin n → Fin r}
    (hc : ∀ i j, c i = c j → (General.embed I).law i = (General.embed I).law j) :
    ∃ j ≤ levels η r, ∃ q ∈ Set.Icc 0 (4*online I),
      count I q ≤ A η j ∧ ready I η q := by
  by_contra hf
  have bad (j : ℕ) (hj : j ≤ levels η r) (q : ℝ) (hq : 0 ≤ q)
      (h4 : q ≤ 4*online I) (hy : count I q ≤ A η j)
      (hm : ∀ x, 0 ≤ x → count I x ≤ A η j → q ≤ x) :=
    fail I h he ho hq hy hm (fun hh ↦ hf ⟨j,hj,q,⟨hq,h4⟩,hy,hh⟩)
  have go (j : ℕ) (hj : j ≤ levels η r) :
      ∃ q, 0 ≤ q ∧ q + j*(η*online I) ≤ 4*online I ∧
        η*online I < q ∧ count I (q-η*online I) ≤ A η (j+1) ∧
        (1/η)^4 * ((named I η q).card:ℝ) ≤ A η (j+1) ∧
        j < ((named I η q).image c).card := by
    induction j with
    | zero =>
      obtain ⟨q,hq,hy,hm⟩ := quantile I (A_ge h he 0) ho
      have h4 := hm _ (by positivity) ((start I ho).trans (A_ge h he 0))
      obtain ⟨hl,hh,hx⟩ := bad 0 hj q hq h4 hy hm
      have hs := few I h ho (gain_cap I hq (A_ge h he 0) hy) hq
      have hp : 0 < (named I η q).card := by
        by_contra! hb
        rw [show (named I η q).card = 0 by omega,Nat.cast_zero,mul_zero] at hx
        linarith [A_ge h he 0]
      refine ⟨q,hq,by simpa using h4,hl,hh,?_,card_pos.mpr ((card_pos.mp hp).image _)⟩
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans (jump h he _ _ hs)
    | succ j ih =>
      obtain ⟨x,_,hx,hl,hh,hw,hc'⟩ := ih (by omega)
      obtain ⟨q,hq,hy,hm⟩ := quantile I (A_ge h he (j+1)) ho
      have hq' := hm _ (sub_nonneg.mpr hl.le) hh
      have h4 : q ≤ 4*online I := by
        linarith only [hx,hq',mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (mul_pos h ho).le,
          mul_pos h ho]
      obtain ⟨hlt,hy',hx'⟩ := bad _ hj q hq h4 hy hm
      have hp : ((named I η x).card:ℝ) < (named I η q).card :=
        lt_of_mul_lt_mul_left (hw.trans_lt hx') (by positivity)
      have hs := few I h ho (gain_cap I hq (A_ge h he _) hy) hq
      refine ⟨q,hq,?_,hlt,hy',?_,Nat.succ_le_of_lt hc' |>.trans_lt
        (new_type I hc (by linarith only [hq',mul_pos h ho]) (by exact_mod_cast hp))⟩
      · rw [Nat.cast_succ]
        linarith only [hx,hq']
      · exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans
          (jump h he _ _ hs)
  obtain ⟨q,_,hq,hq',_,_,hc'⟩ := go (levels η r) le_rfl
  have hcard : ((named I η q).image c).card ≤ r := by simpa using card_le_univ ((named I η q).image c)
  have hlev : levels η r = ⌈4/η⌉₊ := by unfold levels at *; omega
  rw [hlev] at hq
  have h₁ := (div_le_iff₀ h).mp (Nat.le_ceil (4/η))
  linarith only [hq,hq',mul_le_mul_of_nonneg_right h₁ ho.le,mul_pos h ho]

end Scan

end ProphetSeparation.Online

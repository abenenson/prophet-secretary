module

public import ProphetSeparation.Online.Prefix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace ProphetSeparation.Online
open Finset

open Flags

/-! Two scalar potentials sum the sampling errors without dependence
on the number of offers. -/

namespace SumBound
open Real

def root (s x : ℝ) := min 1 (√(x/s))
def logs (s x : ℝ) := log ((s+x)/s)

variable {η o s x δ : ℝ}

private theorem early (hs : 0 < s) (hx : 0 ≤ x) (he : x+1 ≤ s)
    (hu : 0 ≤ η) (ho : 0 ≤ o) (ha : η ≤ 1) (hd : δ ≤ o/s) :
    √(η^5*o*δ/(x+1)) ≤ 2*η*o*(root s (x+1) - root s x) := by
  have hp : 0 < x+1 := by positivity
  let a := √((x+1)/s)
  let b := √(x/s)
  have h1 : a ≤ 1 := sqrt_le_one.mpr ((div_le_one hs).mpr he)
  have h2 : b ≤ a := sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hs.le)
  have h3 : a^2 = (x+1)/s := sq_sqrt (by positivity)
  have h4 : b^2 = x/s := sq_sqrt (by positivity)
  have h5 : 1/s ≤ (a-b) * (2*a) := by
    rw [show 1/s = (x+1)/s - x/s by ring,← h3,← h4]
    nlinarith only [sq_nonneg (a-b)]
  rw [root,root,min_eq_right h1,min_eq_right (h2.trans h1)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < a)
  refine le_trans (b := η*o*(1/s)) ?_ (by linarith only [mul_le_mul_of_nonneg_left h5 (mul_nonneg hu ho)])
  rw [← sqrt_sq (show 0 ≤ a by positivity),← sqrt_mul' _ (sq_nonneg a)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [h3]
  have he' := pow_le_pow_of_le_one hu ha (by decide : 2 ≤ 5)
  rw [le_div_iff₀ hs] at hd
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ η^5*o),
    mul_le_mul_of_nonneg_right he' (sq_nonneg o)]

private theorem log_step (hs : 0 < s) (hx : 0 ≤ x) :
    1/(s+(x+1)) ≤ logs s (x+1) - logs s x := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < (s+x)/(s+(x+1)))
  rw [log_div (by positivity) (by positivity)] at h
  have he : (s+x)/(s+(x+1)) = 1 - 1/(s+(x+1)) := by field_simp; ring
  unfold logs
  rw [log_div (by positivity) hs.ne', log_div (by positivity) hs.ne']
  rw [he] at h
  linarith

theorem step (hs : 0 < s) (hx : 0 ≤ x)
    (hu : 0 ≤ η) (ho : 0 ≤ o) (ha : η ≤ 1) (hn : 0 ≤ δ) (hd : δ ≤ o/s) :
    √(η^5*o*δ/(x+1)) ≤
      2*η*o*(root s (x+1)-root s x) + η*δ + 2*η^4*o*(logs s (x+1)-logs s x) := by
  have hl := log_step hs hx
  rcases le_total (x+1) s with he|he
  · exact ((early hs hx he hu ho ha hd).trans (le_add_of_nonneg_right (mul_nonneg hu hn))).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) ((by positivity : 0 ≤ 1/(s+(x+1))).trans hl)))
  have hh : 0 ≤ root s (x+1)-root s x :=
    sub_nonneg.mpr (min_le_min le_rfl
      (sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hs.le)))
  have h1 : 1/(x+1) ≤ 2*(logs s (x+1)-logs s x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by norm_num))
    rw [← mul_div_assoc]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  let a := η * δ
  let b := η^4*o * (1/(x+1))
  have h2 : b ≤ 2*η^4*o*(logs s (x+1)-logs s x) := by
    unfold b
    linarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ η^4*o)]
  have h3 : √(η^5*o*δ/(x+1)) ≤ a+b := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [show η^5*o*δ/(x+1) = a*b by unfold a b; ring]
    nlinarith only [sq_nonneg a,sq_nonneg b,show 0 ≤ a*b by positivity]
  exact h3.trans (add_le_add (le_add_of_nonneg_left (mul_nonneg (by positivity) hh)) h2)


theorem sum_bound {H : ℕ} {A : ℝ} {d : ℕ → ℝ}
    (hη : 0 < η) (ha : η ≤ 1/100) (ho : 0 ≤ o)
    (hA : 0 < A) (hlog : log (1+4*A) ≤ 100/η^2)
    (hn : ∀ i, 0 ≤ d i) (hd : ∀ i, d i ≤ 4*A*o / H)
    (ht : ∑ i ∈ range H, d i ≤ 2*o) :
    (∑ i ∈ range H, √(η^5*o*d i/((i:ℝ)+1))) ≤ 6*η*o := by
  by_cases h : H = 0
  · rw [h,range_zero,sum_empty]; positivity
  let s := (H:ℝ)/(4*A)
  have hs : 0 < s := by positivity
  let p := fun j : ℕ ↦ 2*η*o*root s j + 2*η^4*o*logs s j
  have he (i : ℕ) :
      √(η^5*o*d i/((i:ℝ)+1)) ≤ p (i+1)-p i + η*d i := by
    have hb : d i ≤ o/s := (hd i).trans_eq (by unfold s; field_simp)
    have hw := step hs (Nat.cast_nonneg i) hη.le ho (by linarith) (hn i) hb
    unfold p
    rw [Nat.cast_succ]
    linarith only [hw]
  refine (sum_le_sum fun i _ ↦ he i).trans ?_
  rw [sum_add_distrib,sum_range_sub,← mul_sum]
  have h₀ : p 0 = 0 := by simp [p,root,logs,hs.ne']
  have h₁ : root s H ≤ 1 := min_le_left _ _
  have h₂ : logs s H ≤ 100/η^2 := by
    have eq : (s+H)/s = 1+4*A := by unfold s; field_simp
    rw [logs,eq]; exact hlog
  have hs' : 2*η^4*o*(100/η^2) ≤ 2*η*o := by
    rw [show 2*η^4*o*(100/η^2) = (100*η)*(2*η*o) by field_simp]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  rw [h₀,sub_zero]
  unfold p
  linarith only [mul_le_mul_of_nonneg_left ht hη.le,
    mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*η*o),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*η^4*o), hs']

end SumBound

namespace Market
variable {n : ℕ} (m : Market n)

theorem delta_nn (i : ℕ) : 0 ≤ m.delta i := (gain_mem _ (m.hq.trans (m.v_ge i))).1

theorem delta_cap (i : ℕ) :
    m.delta i ≤ (∑ j, gain (m.I j) m.q) / m.L.card := by
  rw [delta,Q_gain _ _ (m.hq.trans (m.v_ge _))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (sum_le_sum fun j _ ↦ ganti (m.I j) (m.v_ge i)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ ↦ (gain_mem _ m.hq).1)

/-- Starting the mixture recursion above the true optimum bounds
aggregate gain by one more copy of that optimum. -/
theorem delta_sum :
    (∑ i ∈ range m.L.card, m.delta i) ≤ 2*online m.I := by
  let o := online m.I
  have ho := online_nonneg m.I
  have hg := (sum_le_sum_of_subset_of_nonneg (subset_univ m.L)
    (fun i _ _ ↦ (gain_mem (m.I i) ho).1)).trans (total_gain m.I)
  have ht : m.L.card * gain m.Q o ≤ o := by
    rw [Q_gain _ _ ho]
    by_cases he : m.L.card = 0
    · simpa [he] using ho
    rw [mul_div_cancel₀ _ (by positivity)]
    exact hg
  have hv (k : ℕ) : m.v k ≤ m.q+o + k*gain m.Q o := by
    induction k with
    | zero => simpa using ho
    | succ k ih =>
      rw [v_succ,Nat.cast_succ]
      refine (T_mono m.Q ih).trans ?_
      rw [T_eq]
      have hn : o ≤ m.q+o+k*gain m.Q o := by
        have hh := m.hq
        have hh' := (gain_mem m.Q ho).1
        exact le_add_of_le_of_nonneg (le_add_of_nonneg_left hh) (mul_nonneg (Nat.cast_nonneg _) hh')
      linarith only [ganti m.Q hn]
  have he (i : ℕ) : m.delta i = m.v (i+1) - m.v i := by rw [v_succ,T_eq,delta]; ring
  simp_rw [he]
  rw [sum_range_sub,v_zero]
  linarith only [hv m.L.card,ht]

theorem error {η A : ℝ} (hη : 0 < η) (ha : η ≤ 1/100)
    (hA : 0 < A) (hlog : Real.log (1+4*A) ≤ 100/η^2)
    (hcap : ∑ i, gain (m.I i) m.q ≤ 4*A*online m.I) :
    m.total (η^5*online m.I) m.L.card ≤ 6*η*online m.I :=
  SumBound.sum_bound hη ha (online_nonneg _) hA hlog m.delta_nn
    (fun i ↦ (m.delta_cap i).trans (div_le_div_of_nonneg_right hcap (by positivity))) m.delta_sum

end Market

end ProphetSeparation.Online

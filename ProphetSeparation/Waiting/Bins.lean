module

public import ProphetSeparation.Waiting.Intensity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A finite clock for the optimal wait

Divide the first fifth of the horizon into 25 bins. On each bin use
an affine comparison function with slope fixed at the start of the
induction step. The bound applies to every pending set at the bin boundary.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Wait

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n) (d : ℝ)


variable {I d} {ε a b c m u : ℝ}

/-- A lower bound on waiting time, uniform over all residual subsets. -/
def Holds (I : Instance n) (d h w : ℝ) :=
  ∀ S : Finset (Fin n), h^S.card * w ≤ waitVol I d S (1-h)

/-- Calendar-time expression for the scaled affine comparison on one bin. -/
def affine (a c m : ℝ) (k : ℕ) (t : ℝ) :=
  (1-t)^k * (c + m*((1-t)-a))

/-- Remaining horizon at the `k`-th bin boundary, counted from the short end. -/
def horizon (H : ℝ) (k : ℕ) := 0.8*H + k*(H/125)

/-- Lower bound on expected remaining wait at that boundary. -/
def floorWait (H : ℝ) (k : ℕ) := 23/250*H * (1 - (23/25)^k)

theorem affine_deriv (a c m : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivWithinAt (affine a c m k)
      (-((k:ℝ)*(1-t)^(k-1) * (c+m*((1-t)-a)) + (1-t)^k*m)) (Ici t) t := by
  have he := (hasDerivAt_id' t).const_sub (1:ℝ)
  convert ((he.pow k).mul (((he.sub_const a).const_mul m).const_add c)).hasDerivWithinAt using 1
  · rfl
  simp only [Pi.pow_apply]
  ring

private theorem pow_factor (h : ℝ) (k : ℕ) :
    h * ((k:ℝ)*h^(k-1)) = k*h^k := by
  cases k with
  | zero => simp
  | succ k => rw [Nat.succ_sub_one, pow_succ]; ring

theorem WaitTight.bin (ht : WaitTight I d ε) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hd : 0.2 ≤ d*a) (hc : 0 ≤ c) (hm : m ∈ Icc (0:ℝ) 1)
    (hlim : 8 * (c + m*(b-a)) ≤ a*(1-m)) (hw : Holds I d a c) :
    Holds I d b (c+m*(b-a)) := by
  suffices ∀ S : Finset (Fin n), ∀ t ∈ Icc (1-b) (1-a),
      affine a c m S.card t ≤ waitVol I d S t by
    intro S
    simpa only [affine, sub_sub_cancel] using this S (1-b) ⟨le_rfl, sub_le_sub_left hab 1⟩
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro t htm
    refine backward htm.2 (by unfold affine; fun_prop) (cont_wait I d ht.rate _)
      (fun u _ ↦ affine_deriv a c m S.card u)
      (fun u _ ↦ wait_deriv I d ht.rate _ u)
      (by simpa [affine] using hw S) fun u hu ↦ ?_
    have hl := htm.1.trans hu.1
    have h1 : a ≤ 1-u := by linarith only [hu.2]
    have h2 : 1-u ≤ b := by linarith only [hl]
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨by linarith only [hl, hb], by linarith only [ha, h1]⟩
    have hp := ha.trans_le h1
    have hs := ht.prob_sum S hu' (hd.trans (mul_le_mul_of_nonneg_left h1 ht.rate))
    let w := c+m*((1-u)-a)
    have hz : 0 ≤ w := add_nonneg hc (mul_nonneg hm.1 (sub_nonneg.mpr h1))
    have he : 8*w ≤ (1-u)*(1-m) := by
      unfold w
      linarith only [hlim, mul_le_mul_of_nonneg_left h2 hm.1,
        mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hm.2)]
    have hsum : ((S.card:ℝ)-8) * ((1-u)^S.card*w) ≤
        (1-u) * ∑ i ∈ S, prob I d S i u * waitVol I d (S.erase i) u := by
      refine (mul_le_mul_of_nonneg_right hs (mul_nonneg (pow_nonneg hp.le _) hz)).trans ?_
      rw [sum_mul, mul_sum]
      refine sum_le_sum fun i hi ↦ ?_
      have hi' := ih (S.erase i) (erase_ssubset hi) u ⟨hl, hu.2.le⟩
      have ht' := mul_le_mul_of_nonneg_left hi' hp.le
      rw [affine, ← mul_assoc, ← pow_succ', card_erase_add_one hi] at ht'
      rw [mul_left_comm (1-u)]
      exact mul_le_mul_of_nonneg_left ht' (prob_mem I d S i u).1
    apply le_of_mul_le_mul_left _ hp
    have he' := mul_le_mul_of_nonneg_left he (pow_nonneg hp.le S.card)
    have hx := congrArg (· * w) (pow_factor (1-u) S.card)
    unfold w at hsum he' hx
    linarith only [hsum, he', hx]

theorem floorWait_step (H : ℝ) (k : ℕ) :
    floorWait H (k+1) = floorWait H k + (23/25)^(k+1)*(horizon H (k+1)-horizon H k) := by
  unfold floorWait horizon
  rw [pow_succ]
  push_cast
  ring

theorem WaitTight.bins (ht : WaitTight I d ε) {H : ℝ} (hH : H ∈ Icc (0:ℝ) 1)
    (hd : 0.25 ≤ d*H) {k : ℕ} (hk : k ≤ 25) :
    Holds I d (horizon H k) (floorWait H k) := by
  have hp : 0 < H := lt_of_le_of_ne hH.1 fun he ↦ by rw [← he] at hd; linarith
  have hm (j : ℕ) : (23/25:ℝ)^j ∈ Set.Icc 0 1 :=
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  induction k with
  | zero =>
    intro S
    simp only [floorWait, pow_zero, sub_self, mul_zero]
    exact wait_nn I d S (sub_le_self _ (by unfold horizon; positivity))
  | succ k ih =>
    have hl : 0.8*H ≤ horizon H k := le_add_of_nonneg_right (by positivity)
    have hu : horizon H (k+1) ≤ 1 := by
      have he : ((k+1:ℕ):ℝ) ≤ 25 := by exact_mod_cast hk
      unfold horizon
      linarith only [mul_le_mul_of_nonneg_right he hp.le, hH.2]
    rw [floorWait_step]
    refine ht.bin (lt_of_lt_of_le (by positivity) hl) ?_ hu ?_ ?_ (hm (k+1)) ?_
      (ih (Nat.le_of_succ_le hk))
    · unfold horizon
      push_cast
      linarith only [hp]
    · linarith only [hd, mul_le_mul_of_nonneg_left hl ht.rate]
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr (hm k).2)
    rw [← floorWait_step]
    rw [floorWait, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (show 8 * (23/250*H) ≤ horizon H k by linarith)
      (sub_nonneg.mpr (hm (k+1)).2)

theorem WaitTight.wait_lower (ht : WaitTight I d ε) {H : ℝ} (hH : H ∈ Icc (0:ℝ) 1)
    (hd : 0.25 ≤ d*H) (S : Finset (Fin n)) :
    H^S.card * (0.0798*H) ≤ waitVol I d S (1-H) := by
  have he := ht.bins hH hd (k := 25) le_rfl S
  rw [show horizon H 25 = H by unfold horizon; push_cast; ring] at he
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hH.1 _)) he
  unfold floorWait
  norm_num
  linarith only [hH.1]

end ProphetSeparation.Wait

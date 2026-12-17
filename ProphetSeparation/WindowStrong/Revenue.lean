module

public import ProphetSeparation.WindowStrong.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Revenue from a named label

A high-score rival beats the named label with high probability when
its type occurs. A two-coordinate independence identity bounds the cost
of reserving the named label even when such a rival wins.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WindowStrong

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n)


open Date Wait
open Window (mean_sub mean_add mean_mul mean_mul_right Ranked)

variable (w : Selector n) (j : Fin n)

/-- Expected value of a given label on the event it wins. -/
def own := (I j).mean (fun x ↦ choiceProb I w j x * x)

/-- Revenue of the high-score rivals under the offline rule. -/
def prizes := off I w j (fun i x ↦ high I w i x * x)

/-- Total mass of high-score rival types before weighting by winning probability. -/
def rawHigh := ∑ i ∈ univ.erase j, (I i).mean (high I w i)

/-- The band of scores between the two tails. -/
def middle (γ : ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  if γ ≤ choiceProb I w i x ∧ choiceProb I w i x ≤ 0.97 then 1 else 0

variable {I w} {d ε : ℝ}

theorem raw_compare : rivals I w j ≤ rawHigh I w j ∧
    0.97 * rawHigh I w j ≤ rivals I w j := by
  unfold rivals rawHigh off
  rw [mul_sum]
  constructor
  · refine sum_le_sum fun i _ ↦ mean_mono (I i) fun x _ ↦ ?_
    exact mul_le_of_le_one_left (high_mem i x).1 (choiceProb_mem I w i x).2
  refine sum_le_sum fun i _ ↦ ?_
  rw [← mean_mul]
  refine mean_mono (I i) fun x _ ↦ ?_
  unfold high
  split <;> linarith

private theorem independent {i : Fin n} (hne : i ≠ j) (f g : ℝ → ℝ) :
    joint I (fun y ↦ f (y i) * g (y j)) = (I i).mean f * (I j).mean g := by
  have he := joint_prod_on I {i,j} (fun k v ↦ if k = i then f v else g v)
  simpa [hne, hne.symm] using he

private theorem joint_add (f g : (Fin n → ℝ) → ℝ) :
    joint I (fun y ↦ f y + g y) = joint I f + joint I g := by
  simp only [joint, mul_add, sum_add_distrib]

private theorem joint_mul (c : ℝ) (f : (Fin n → ℝ) → ℝ) :
    joint I (fun y ↦ c * f y) = c * joint I f := by
  unfold joint
  rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

private theorem joint_sum (S : Finset (Fin n)) (f : Fin n → (Fin n → ℝ) → ℝ) :
    joint I (fun y ↦ ∑ i ∈ S, f i y) = ∑ i ∈ S, joint I (f i) := by
  simp only [joint, mul_sum]
  exact sum_comm

theorem high_correction (h : WaitTight I d ε) (w : Selector n) :
    own I w j + 0.723 * rivals I w j ≤
      (I j).mean id + rawHigh I w j * (0.723 - (I j).mean id) := by
  have h₁ : own I w j = joint I (fun y ↦ if w y = j then y j else 0) := by
    have ht := choice_transfer I w {j} (fun _ v ↦ v)
    rw [own, ← sum_singleton (f := fun i ↦ (I i).mean (fun x ↦ choiceProb I w i x * x)), ht]
    refine congrArg (joint I) (funext fun y ↦ ?_)
    by_cases he : w y = j <;> simp [he]
  have h₂ : rawHigh I w j * (0.723 - (I j).mean id) =
      joint I (fun y ↦ ∑ i ∈ univ.erase j, high I w i (y i) * (0.723 - y j)) := by
    rw [rawHigh, sum_mul, joint_sum (f := fun i y ↦ high I w i (y i) * (0.723 - y j))]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [independent j (mem_erase.mp hi).1 (high I w i) (fun x ↦ 0.723-x),
      mean_sub, mean_const]
    rfl
  rw [h₁, rivals, off, choice_transfer, ← joint_mul, ← joint_add, h₂,
    ← joint_coord I j id, ← joint_add]
  refine joint_mono I fun y hy ↦ ?_
  have hle := sub_nonneg.mpr (h.cap j _ (hy j))
  have hp := (I j).value_nonneg _ (hy j)
  have hn (i : Fin n) (_ : i ∈ univ.erase j) : 0 ≤ high I w i (y i) * (0.723-y j) :=
    mul_nonneg (high_mem i _).1 hle
  by_cases hj : w y = j
  · simpa [hj] using sum_nonneg hn
  have hi := mem_erase.mpr ⟨hj, mem_univ (w y)⟩
  rw [ite_eq_right hj, ite_eq_left hi, id_eq]
  have he := single_le_sum hn hi
  have hs := mul_le_of_le_one_left hp (high_mem (I := I) (w := w) (w y) (y (w y))).2
  linarith only [he, hs]

theorem named_revenue (h : WaitTight I d ε) (w : Selector n) :
    own I w j - 0.723 * 0.03 * rivals I w j / 0.97 ≤
      (1-rivals I w j) * (I j).mean id := by
  obtain ⟨hl, hu⟩ := raw_compare (I := I) (w := w) j
  have hx : 0 ≤ (I j).mean id := mean_nn (I j) (fun x hx ↦ (I j).value_nonneg x hx)
  norm_num
  linarith only [high_correction j h w, hu, mul_le_mul_of_nonneg_right hl hx]

theorem off_total : off I w j (fun _ _ ↦ 1) = 1 - (I j).mean (choiceProb I w j) := by
  have he := choice_total I w
  rw [← add_sum_erase _ _ (mem_univ j)] at he
  simp only [off, mul_one]
  linarith only [he]

theorem low_off {γ : ℝ} (hw : Ranked w) (hg : 0 ≤ γ) : off I w j (low I w γ) ≤ γ := by
  have he := low_tail (I := I) hw hg
  rw [Window.amount, ← add_sum_erase _ _ (mem_univ j)] at he
  unfold off
  refine le_trans (le_add_of_nonneg_left ?_) he
  exact mean_nn _ fun x _ ↦ mul_nonneg (choiceProb_mem I w j x).1
    (by unfold low; split <;> norm_num)

theorem off_add (I : Instance n) (w : Selector n) (f g : Fin n → ℝ → ℝ) :
    off I w j (fun i x ↦ f i x + g i x) = off I w j f + off I w j g := by
  simp only [off, mul_add, mean_add, sum_add_distrib]

theorem prizes_nn (I : Instance n) (w : Selector n) : 0 ≤ prizes I w j := by
  unfold prizes off
  refine sum_nonneg fun i _ ↦ mean_nn (I i) fun x hx ↦ ?_
  exact mul_nonneg (choiceProb_mem I w i x).1
    (mul_nonneg (high_mem i x).1 ((I i).value_nonneg x hx))

theorem moderate_lower (hw : Ranked w) {γ : ℝ} (hg : 0 ≤ γ) :
    1 - (I j).mean (choiceProb I w j) - rivals I w j - γ ≤ off I w j (middle I w γ) := by
  have he : off I w j (fun _ _ ↦ 1) ≤
      off I w j (fun i x ↦ high I w i x + low I w γ i x + middle I w γ i x) := by
    refine sum_le_sum fun i _ ↦ sum_le_sum fun v hv ↦ ?_
    have hm := (I i).mass_nonneg v hv
    rcases hm.eq_or_lt with hz | hp
    · simp [← hz]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (choiceProb_mem I w i v).1) hm
    simp only [high, low, middle]
    split_ifs <;> grind
  rw [off_total, off_add, off_add] at he
  unfold rivals
  linarith only [he, low_off (I := I) j hw hg]

theorem prize_cover (ht : WaitTight I d ε) (hw : Ranked w) :
    1 - 0.723 * (0.003 + off I w j (middle I w 0.003)) ≤ own I w j + prizes I w j + d := by
  have he : off I w j (fun _ v ↦ v) ≤ prizes I w j +
      0.723*(off I w j (low I w 0.003) + off I w j (middle I w 0.003)) := by
    unfold prizes off
    rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    rw [← mean_add, ← mean_mul, ← mean_add]
    refine sum_le_sum fun v hv ↦ ?_
    have hm := (I i).mass_nonneg v hv
    rcases hm.eq_or_lt with hz | hp
    · simp [← hz]
    refine mul_le_mul_of_nonneg_left ?_ hm
    have hx := ht.cap i v hv
    have hn := (choiceProb_mem I w i v).1
    have he' := mul_le_mul_of_nonneg_left hx hn
    simp only [high, low, middle]
    split_ifs <;> first | linarith only [hn, he'] | grind
  have hp := Window.ranked_optimal I hw
  rw [Window.amount, ← add_sum_erase _ _ (mem_univ j)] at hp
  change own I w j + off I w j (fun _ v ↦ v) = prophet I at hp
  linarith only [ht.norm, hp, he, low_off (I := I) j hw (by norm_num : (0:ℝ) ≤ 0.003)]

end ProphetSeparation.WindowStrong

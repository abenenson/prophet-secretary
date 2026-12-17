module

public import ProphetSeparation.Conflict.Block
public import ProphetSeparation.Barrier.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Threshold actions on the eight-price instance

`threshold_le` bounds the Bellman step below by the payment from a fixed
threshold. The policy takes the jackpot, takes the suffix of the list of
intermediate prices above the cut and otherwise continues. `action_valid`
uses different cuts according to whether the sure offer is still pending.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Conflict

open Upper Barrier.Example

/-- Profile shared with the first-eligible barrier. -/
def profile : Profile := grid.profile valid

/-- Individual competitor on the barrier instance. -/
def draw : Law := profile.competitor (N := 10^8) (K := 10^16) (by norm_num) (by norm_num)

/-- The intermediate prices in thousandths, in increasing order. -/
def prices : List ℕ := [1192, 1222, 1253, 1282, 1316, 1349, 1383, 1420]

theorem prices_eq : profile.vs = prices.map (unit 1000) := by
  norm_num [profile, grid, Grid.profile, Index.prices, prices, unit]

theorem rate_eq : profile.p = 43 / 800 := by
  norm_num [profile, grid, Grid.profile, unit]

theorem sure_eq : profile.a = 822 / 1000 := by
  norm_num [profile, grid, Grid.profile, unit]

/-- Probability of continuing past a competitor when `k` intermediate
prices are eligible, on the integer scale. -/
def stay (k : ℕ) : ℕ := scale - 1 - 537500000000000 * k

/-- Immediate expected payment on the integer scale when the first `cut`
intermediate prices are rejected. -/
def offer (cut : ℕ) : ℕ := 10^16 + 537500000000 * (prices.drop cut).sum

private theorem suffix_le (vs : List ℕ) (cut : ℕ) (w y : ℝ) :
    w * (vs.drop cut).sum / 1000 - (vs.drop cut).length * y ≤
      total (fun v ↦ max (w * v) y - y) (vs.map (unit 1000)) := by
  induction vs generalizing cut with
  | nil => simp [total]
  | cons v vs ih =>
    rw [List.map_cons, total]
    cases cut with
    | zero =>
      simp only [List.drop_zero, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h := ih 0
      simp only [List.drop_zero] at h
      have hv := le_max_left (w * unit 1000 v) y
      unfold unit at *
      push_cast at *
      linarith only [h, hv]
    | succ cut =>
      rw [List.drop_succ_cons]
      exact (ih cut).trans (le_add_of_nonneg_left (sub_nonneg.mpr (le_max_right _ _)))

theorem stay_eq (k : ℕ) (hk : k ≤ 8) :
    val (stay k) = 1 - (1 / 10^16 + 43 / 800 * k) / 10^8 := by
  have h : 537500000000000 * k ≤ scale - 1 := by unfold scale; omega
  rw [val, unit, stay, Nat.cast_sub h, Nat.cast_sub (by decide : 1 ≤ scale)]
  norm_num [scale]
  ring

/-- A fixed suffix of the prices gives an affine minorant of the Bellman step. -/
theorem threshold_le (cut : ℕ) (w y : ℝ) (hy : 0 ≤ y) :
    val (stay (prices.drop cut).length) * y + val (offer cut) * w ≤ step draw w y := by
  have hk : (prices.drop cut).length ≤ 8 := by
    rw [List.length_drop]
    exact (Nat.sub_le _ _).trans (by decide)
  rw [step, draw, Profile.mean_eq, mul_zero, max_eq_right hy, rate_eq, prices_eq, stay_eq _ hk]
  refine le_trans ?_ (add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (sub_le_sub (le_max_left _ _) le_rfl) (by positivity))
    (mul_le_mul_of_nonneg_left (suffix_le prices cut w y) (by positivity))) (by positivity)))
  unfold offer val unit scale
  push_cast
  exact le_of_eq (by ring)


/-- One competitor takes up a fraction `10⁻⁸` of the initial population. -/
def tick : ℕ := 10^16

/-- The sure offer on the same fixed-point scale. -/
def surePrice : ℕ := 822 * 10^21

theorem val_sure : val surePrice = profile.a := by
  rw [sure_eq]
  norm_num [val, unit, surePrice, scale]

/-- Reject the lowest `b` intermediate prices when the sure label is gone
and the lowest `c` when it is pending. At the sure label itself `wait`
chooses between continuing with competitors alone and stopping. -/
def action (b c : ℕ) (wait : Bool) : Block where
  f := stay (prices.drop b).length
  g := offer b
  a := if wait then down tick (stay (prices.drop b).length) else 0
  b := stay (prices.drop c).length
  c := offer c
  d := if wait then down tick (offer b) else down tick surePrice
  t := tick

/-- Each of the two decisions at the sure label is dominated by the
corresponding maximum in the subset Bellman recursion. -/
private theorem at_sure (b c : ℕ) (wait : Bool) (j : ℕ)
    (hu : (action b c wait).plain (solo draw j) ≤ solo draw (j + 1)) :
    val (action b c wait).a * solo draw j + val (action b c wait).d ≤
      val tick * max profile.a (solo draw (j + 1)) := by
  cases wait
  · have h₀ : val 0 = 0 := by simp [val, unit]
    simp only [action, Bool.false_eq_true, ↓reduceIte, h₀, zero_mul, zero_add]
    refine (val_down _ _).trans (mul_le_mul_of_nonneg_left ?_ (nn _))
    rw [val_sure]
    exact le_max_left _ _
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu.trans (le_max_right _ _)) (nn tick))
    simp only [action, ↓reduceIte, Block.plain]
    rw [mul_add, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right (val_down _ _) (solo_nonneg _ _))
      (val_down _ _)

/-- The block bounds apply at every remaining count with the same original law. -/
theorem action_valid (b c : ℕ) (wait : Bool) :
    Valid profile.a (val tick) draw (action b c wait) 1 := by
  intro j
  have hu : (action b c wait).plain (solo draw j) ≤ solo draw (j + 1) := by
    rw [solo]
    simpa only [Block.plain, action, mul_one] using
      threshold_le b 1 _ (solo_nonneg draw j)
  refine ⟨hu, ?_, ?_⟩
  · have hy : 0 ≤ scaled profile.a draw (val tick) j :=
      mul_nonneg (mul_nonneg (by positivity) (nn _)) (live_nonneg _ profile.base _ _)
    have hm := threshold_le c ((j + 1 : ℝ) * val tick) _ hy
    have hs := at_sure b c wait j hu
    rw [scaled_succ _ _ _ (nn _)]
    refine le_trans ?_ (add_le_add hm hs)
    simp only [Block.pending, action]
    exact le_of_eq (by ring)
  · simp only [action, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

/-- The finite online optimum on the original labelled instance. -/
theorem online_eq_live : online instance8 = live profile.a draw (10^8) := by
  exact online_eq profile.a profile.base draw _

end ProphetSeparation.Conflict

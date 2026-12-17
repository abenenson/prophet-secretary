module

public import ProphetSeparation.WindowStrong.Potential
public import ProphetSeparation.Trapezoid
public import ProphetSeparation.Waiting.Transport
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The activation clock forces a large share

A single schedule is followed through 64 panels. At each knot its
normalized progress dominates the canonical-chain potential. The resulting
window rule pays both the prize and the time component directly.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WindowStrong

open Finset


open Date Clock Certificate

variable {n : ℕ} {I : Instance n} {w : Selector n}

/-- Every label's share of the offline optimum is at most 0.18. -/
def Diffuse (I : Instance n) (w : Selector n) :=
  ∀ i, (I i).mean (choiceProb I w i) ≤ 0.18

variable (s : Schedule I w 0.7224) {h t : ℝ}

private theorem local_bound (hd : Diffuse I w) (i : Fin n)
    (ht : 0 ≤ t) (hh : 0 ≤ h) (hk : s.clock t = 0.7224 * h) :
    ∃ p, Chain.Support (potential h) (s.bid t i)
      (1 - rate I s.x i t) (s.part t i) p := by
  have hc : (0 : ℝ) < 0.7224 := by norm_num
  have hb : s.bid t i ≤ 0.18 := by
    refine le_trans (mean_mono (I i) ?_) (hd i)
    intro x _
    split
    · exact le_rfl
    exact (choiceProb_mem I w i x).1
  have hy := s.part_nonneg i ht
  have hl := s.part_le_bid hc i ht
  refine support hh ⟨s.bid_nonneg t i, hb⟩ (sub_nonneg.mpr (s.rate_le_one t i)) hy ?_
  rw [sub_sub_cancel]
  have he := s.knot_bound hc i ht hk (s.progress_le_one hc ht)
  have hu := mul_nonneg (mul_nonneg hy (sub_nonneg.mpr hl))
    (show 0 ≤ 1 - 0.7224 * s.part t i by linarith)
  linarith only [he, hu, mul_nonneg hy (s.bid_nonneg t i)]

theorem progress_lower (hd : Diffuse I w) (ht : 0 ≤ t)
    (hh : 0 ≤ h) (hk : s.clock t = 0.7224 * h) :
    potential h 1 ≤ s.progress t := by
  choose p hp using fun i ↦ local_bound s hd i ht hh hk
  rw [s.progress_eq (by norm_num)]
  exact Chain.endpoint (fun _ hr _ ↦ potential_le hh hr) hp (s.subset_bound t)

theorem reciprocal (hd : Diffuse I w) {j : ℕ} (hj : j ≤ 64) (ht : 0 ≤ t)
    (hk : s.clock t = 0.7224 * (j/64)) :
    0.7224 ≤ bound j * s.live t := by
  have h := progress_lower s hd ht (by positivity) hk
  rw [s.live_progress (by norm_num) ht]
  exact (knot_cost hj).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h (by norm_num))) (bound_nn j))

theorem time_bound (hd : Diffuse I w) (j : ℕ) (hj : j ≤ 64) :
    ∃ t, 0 ≤ t ∧ s.clock t = 0.7224 * (j/64) ∧ t ≤ budget j / (128 * (scale:ℝ)) := by
  induction j with
  | zero => exact ⟨0, le_rfl, by simp [s.clock_zero], by simp [budget]⟩
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    obtain ⟨l, hl, hel, hbl⟩ := ih hj'
    obtain ⟨r, hr, her⟩ := s.reaches ((↑(j+1:ℕ):ℝ)/64) (by positivity)
    have hlr : l ≤ r := by
      apply (s.clock_strict.le_iff_le hl hr).mp
      rw [hel, her]
      push_cast
      linarith
    have ht := s.trapezoid hl hlr
    rw [hel, her] at ht
    have h1 := (div_le_iff₀ (s.live_pos hl)).mpr (reciprocal s hd hj' hl hel)
    have h2 := (div_le_iff₀ (s.live_pos hr)).mpr (reciprocal s hd hj hr her)
    rw [div_eq_mul_inv] at h1 h2
    refine ⟨r, hr, her, ?_⟩
    rw [budget]
    unfold bound scale at h1 h2
    unfold scale at hbl ⊢
    push_cast at h1 h2 ht hbl ⊢
    linarith only [ht, h1, h2, hbl]

theorem enough_time (hd : Diffuse I w) : 0.7224 ≤ s.clock 1 := by
  obtain ⟨t, ht, he, hu⟩ := time_bound s hd 64 le_rfl
  rw [time_sum] at hu
  have h1 : t ≤ 1 := hu.trans (by norm_num [scale])
  exact (show 0.7224 = s.clock t by rw [he]; norm_num).le.trans
    (s.clock_strict.monotoneOn ht zero_le_one h1)

theorem window_wait (hx : ∀ i v, s.x i v ≤ 1) :
    wait I (windows s.x) = s.clock 1 := by
  have he : wait I (windows s.x) = ∫ u in (0 : ℝ)..1, s.live (1-u) := by
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht ↦ ?_
    exact prod_congr rfl fun i _ ↦ windows_survive I s.x hx i ht.1.le
  rw [he, intervalIntegral.integral_comp_sub_left s.live, sub_self, sub_zero]
  rfl

open Wait

/-- In the capped waiting game some identity has offline share above 0.18. -/
theorem heavy_share {d ε : ℝ} (hw : Window.Ranked w)
    (h : WaitTight I d ε) : ∃ i, 0.18 < (I i).mean (choiceProb I w i) := by
  by_contra! hd
  obtain ⟨s⟩ := schedule_nonempty I w (c := 0.7224) ⟨by norm_num, by norm_num⟩
  have ht := enough_time s hd
  have hx (i v) : s.x i v ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(s.duration i v).1, s.duration_le zero_le_one ht i v⟩
  have hp : Date.payment I (windows s.x) = 0.7224 * prophet I := by
    rw [← Window.ranked_optimal I hw]
    simp only [Date.payment, windows_select I s.x hx, s.exactArea, Window.amount, Law.mean, mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have he := pay_le I d (windows s.x)
  rw [pay, hp, window_wait s (fun i v ↦ (hx i v).2)] at he
  linarith only [he, h.norm, h.barrier, mul_le_mul_of_nonneg_left ht h.rate]

end ProphetSeparation.WindowStrong

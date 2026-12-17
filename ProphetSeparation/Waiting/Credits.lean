module

public import ProphetSeparation.Waiting.Insertion
public import ProphetSeparation.Calibration.Result
public import ProphetSeparation.Window.Risk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Exact credits in the waiting game

The conditional selection equations are imposed on all types, including
types of zero mass. The total expected regret also accounts for the time
component of the guarantee.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Wait

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n) (d : ℝ)


open Date
open Window (amount amount_mul amount_congr avg_amount avg_add avg_sub avg_mean
  expiry opportunity extra extra_nn)

variable (w : Selector n) (μ : Mix (Rule n))

/-- The separation to be proved. -/
def margin : ℝ := 1 / 10^11

/-- Loss budget including the slack needed in the separation argument. -/
def rho : ℝ := 1.01 / 10^11

/-- Conditional credit per unit of offline selection probability. -/
def target := c_first - 1 / 10^13

/-- A choice of exact credits with small mean waiting regret. -/
structure Credits : Prop where
  time : target ≤ μ.avg (wait I)
  eq : ∀ i v, μ.avg (fun b ↦ select I b i v) = target * choiceProb I w i v
  cost : μ.avg (regret I d) ≤ rho

/-- Mixed cost at a type. -/
def bill (i : Fin n) (x : ℝ) := μ.avg fun b ↦ charge I d b i x

/-- Second moment of conditional winning probability for a fixed label. -/
def moment (i : Fin n) := (I i).mean fun x ↦ choiceProb I w i x ^ 2

theorem target_lo : 0.713 < target := by
  unfold target
  linarith [c_first_ge_720]

theorem target_hi : target < 0.7223 := by
  unfold target
  linarith [c_first_bound]

theorem target_pos : 0 < target := lt_trans (by norm_num) target_lo

theorem rho_pos : 0 < rho := by unfold rho; norm_num

theorem getCredits (hn : 0 < n) (h : WaitTight I d margin)
    (hw : amount I (fun i v ↦ choiceProb I w i v * v) = prophet I) :
    ∃ μ : Mix (Rule n), Credits I d w μ := by
  obtain ⟨m, ht, he⟩ := credits I hn w target_pos
    (show target < c_first by unfold target; linarith)
  refine ⟨m, ht, he, ?_⟩
  have hp : m.avg (payment I) = target * prophet I := by
    have he' : payment I = fun e ↦ amount I (fun i v ↦ v * select I e i v) := rfl
    rw [he', avg_amount, ← hw, ← amount_mul]
    refine amount_congr I fun i v _ ↦ ?_
    rw [m.avg_mul, he]
    ring
  unfold regret pay
  rw [avg_sub, m.avg_const, avg_add, hp, m.avg_mul]
  have hc := h.close
  have hx := mul_le_mul_of_nonneg_left ht h.rate
  have hz := congrArg (target * ·) h.norm
  unfold target margin rho at *
  linarith only [hx, hz, hc]

variable {I d w μ}

theorem Credits.avg_expiry (h : Credits I d w μ) :
    μ.avg (fun b ↦ stock I b univ 1) = 1 - target := by
  have he := avg_amount μ I (fun b ↦ select I b)
  simp only [expiry, avg_sub, μ.avg_const, h.eq, amount_mul,
    show amount I (choiceProb I w) = 1 from choice_total I w] at he
  linarith

theorem Credits.rejection (h : Credits I d w μ) (i : Fin n) (v : ℝ) :
    target * (1-choiceProb I w i v) ≤
      μ.avg (fun b ↦ opportunity I b i - select I b i v) := by
  have hnn := μ.avg_nn (fun b ↦ extra_nn I b i)
  unfold extra at hnn
  rw [avg_sub] at hnn
  rw [avg_sub, h.eq]
  linarith only [h.time, hnn]

theorem Credits.cost_label (h : Credits I d w μ) (i : Fin n) :
    (I i).mean (bill I d μ i) ≤ rho := by
  unfold bill
  rw [← avg_mean]
  exact (μ.avg_mono fun b ↦ label_charge I d b i).trans h.cost

theorem Credits.cost_all (h : Credits I d w μ) :
    amount I (bill I d μ) ≤ rho := by
  unfold bill
  rw [← avg_amount]
  exact (μ.avg_mono fun b ↦ (sum_charge I d b).le).trans h.cost

variable (I d w μ)

theorem bill_nn (i : Fin n) (x : ℝ) : 0 ≤ bill I d μ i x :=
  μ.avg_nn fun b ↦ charge_nn I d b i x

theorem moment_nn (i : Fin n) : 0 ≤ moment I w i :=
  mean_nn _ fun _ _ ↦ sq_nonneg _

theorem moment_lower (i : Fin n) :
    (I i).mean (choiceProb I w i) ^ 2 ≤ moment I w i := by
  let p := (I i).mean (choiceProb I w i)
  have he := mean_mono (I i) (f := fun x ↦ 2*p*choiceProb I w i x - p^2)
    (g := fun x ↦ choiceProb I w i x ^ 2)
    fun x _ ↦ by linarith only [sq_nonneg (p - choiceProb I w i x)]
  rw [Window.mean_sub, Window.mean_mul, mean_const] at he
  unfold p at he
  unfold moment
  linarith only [he]

/-- A single seed with survival floor `F` and small fifth-power regret. -/
structure Seed (a : Rule n) (F : ℝ) : Prop where
  lower : 0.222 < F
  upper : F ≤ 0.5
  expiry : F ≤ stock I a univ 1
  cost : regret I d a ≤ 0.00000000612 * F^5

variable {I d w μ}

private theorem fifth_power {z : ℝ} (hz : 0 ≤ z) : 5*z - 4 ≤ z^5 := by
  have hp : 0 ≤ (z-1)^2 * (z^3+2*z^2+3*z+4) := by positivity
  linarith only [hp]

theorem Credits.seed (h : Credits I d w μ) : ∃ a F, Seed I d a F := by
  let ell := fun a ↦ (5 / 0.2777) * stock I a univ 1 - 4
  have hav : 1 < μ.avg ell := by
    unfold ell
    rw [avg_sub, μ.avg_mul, h.avg_expiry, μ.avg_const]
    linarith only [target_hi]
  obtain ⟨a, ha⟩ : ∃ a, regret I d a < rho * ell a := by
    by_contra! hh
    have hh' := μ.avg_mono hh
    rw [μ.avg_mul] at hh'
    linarith only [hh', mul_lt_mul_of_pos_left hav rho_pos, h.cost]
  have hl := lt_of_le_of_lt (regret_nn I d a) ha
  have hp := pos_of_mul_pos_right hl rho_pos.le
  have hb := Window.stock_le_one I a univ zero_le_one le_rfl
  refine ⟨a, min (stock I a univ 1) 0.5, lt_min ?_ (by norm_num), min_le_right _ _,
    min_le_left _ _, ha.le.trans ?_⟩
  · unfold ell at hp
    linarith only [hp]
  unfold rho ell
  rcases le_total (stock I a univ 1) 0.5 with hx | hx
  · rw [min_eq_left hx]
    have hn := stock_nn I a univ (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
    have he := fifth_power (z := stock I a univ 1 / 0.2777) (by positivity)
    rw [div_pow, le_div_iff₀ (by norm_num)] at he
    norm_num at he ⊢
    linarith only [he, pow_nonneg hn 5]
  rw [min_eq_right hx]
  linarith only [hb]

variable {a : Rule n} {F t : ℝ}

theorem Seed.pos (h : Seed I d a F) : 0 < F := lt_trans (by norm_num) h.lower

theorem stock_floor (h : F ≤ stock I a univ 1) (U : Finset (Fin n)) (ht : t ∈ Icc (0 : ℝ) 1) :
    F ≤ stock I a U t := by
  exact h.trans ((Window.stock_antiOn I a univ ht ⟨zero_le_one, le_rfl⟩ ht.2).trans
    (Window.stock_sub I a univ (subset_univ U) ht))

theorem Seed.stock_floor (h : Seed I d a F) (U : Finset (Fin n)) (ht : t ∈ Icc (0 : ℝ) 1) :
    F ≤ stock I a U t := Wait.stock_floor h.expiry U ht

theorem Seed.survive_floor (h : Seed I d a F) (i : Fin n) (ht : t ∈ Icc (0 : ℝ) 1) :
    F ≤ survive I a i t := by
  simpa [stock] using h.stock_floor {i} ht

theorem Seed.gone_floor (h : Seed I d a F) (i : Fin n) (ht : t ∈ Icc (0 : ℝ) 1) :
    F - (1-t) ≤ gone I a i t := by
  have he := h.survive_floor i ht
  rw [survive_eq] at he
  linarith only [he]

end ProphetSeparation.Wait

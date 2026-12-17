module

public import ProphetSeparation.Online.Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace ProphetSeparation.Online.Six
open WidthBarrier Finset

/-! On this instance an arbitrary timed one-bit controller with no designated
labels falls short of the full online value by at least 1/960. Both optima
are attained by positional controllers. -/

variable {s : ℕ}

/-- Use zero-based ranks. Start with a true bit and intersect with coin
membership on each of the first two failures. On the third use union. -/
def bit : Plan 2 where
  update r y i :=
    if r < 2 then (if y = 1 ∧ i.val < 3 then 1 else 0)
    else if y = 1 ∨ i.val < 3 then 1 else 0
  take r y := decide (4 ≤ r ∨ (2 ≤ r ∧ y = 1))

/-- Count failed coins up to two. -/
def three : Plan 3 where
  update _ y i := if i.val < 3 then ⟨min 2 (y.val + 1), by omega⟩ else y
  take _ y := decide (y = 2)

theorem bit_loss : loss bit 6 univ 1 = 48 := by decide +kernel
theorem three_loss : loss three 6 univ 0 = 0 := by decide +kernel

/-- Implement the positional rule, ignoring the visible date. -/
def control (p : Plan s) (x : Fin s) : Controller 6 0 s where
  K := ∅
  budget := by simp
  init := x
  step r y _ i _ v :=
    if v = 1 ∨ (v = 5/8 ∧ p.take r y) then none else some (p.update r y i)
  borel := by
    intro r y i a
    let A := {z : Record 6 × ℝ × ℝ | z.2.2 = 1 ∨ (z.2.2 = 5/8 ∧ p.take r y)}
    have h : MeasurableSet A := by
      unfold A
      rw [Set.ofPred_or,Set.ofPred_and]
      have m : Measurable (fun z : Record 6 × ℝ × ℝ ↦ z.2.2) :=
        measurable_snd.comp measurable_snd
      exact (measurableSet_eq_fun m measurable_const).union
        ((measurableSet_eq_fun m measurable_const).inter (by simp))
    simp only [ite_eq_iff,Set.ofPred_or,Set.ofPred_and]
    exact (h.inter (by simp)).union (h.compl.inter (by simp))

private theorem control_eq (p : Plan s) (x : Fin s) (d : ℕ → ℝ) :
    normalize (control p x) d = p := by
  have hu : (normalize (control p x) d).update = p.update := by
    funext r y i
    norm_num [normalize,act,control]
  have ht : (normalize (control p x) d).take = p.take := by
    funext r y
    cases he : p.take r y <;> norm_num [normalize,act,control,he]
  exact congrArg₂ Plan.mk hu ht

private theorem value_eq (p : Plan s) (y : Fin s) :
    46080 * (231/256 - W p 6 univ y) = loss p 6 univ y := by
  have hc : coins univ = 3 := by decide +kernel
  have hv : V univ = 231/256 := by rw [V,ite_eq_left (mem_univ _),hc]; rfl
  have hs : scale 6 univ = 46080 := by rw [scale,hc]; norm_num [Nat.factorial]
  rw [← hv,← hs]
  exact accounting p 6 univ y (by simp)

private theorem control_reward (p : Plan s) (x : Fin s) :
    (control p x).reward (General.embed game) none = W p 6 univ x := by
  refine Controller.reward_eq_of_fixed_dates _ _ _ fun d ↦ ?_
  have hn : Normal (control p x) d := by
    intro r y i
    norm_num [act,control]
  rw [(fixed_reward _ d).2 hn,control_eq]
  rfl

/-- Dates are visible, but conditioning on the entire vector of ordered
dates fixes a deterministic positional controller. The collision bound
holds for every such vector, hence also after averaging. -/
theorem bit_upper (C : Controller 6 0 2) :
    C.reward (General.embed game) none ≤ 3461/3840 := by
  refine Controller.reward_le_of_fixed_dates _ _ _ fun d ↦ ?_
  refine (fixed_reward C d).1.trans ?_
  have h : (48:ℝ) ≤ loss (normalize C d) 6 univ C.init := by
    exact_mod_cast collision (normalize C d) C.init
  linarith only [value_eq (normalize C d) C.init,h]

theorem bit_attains :
    ∃ C : Controller 6 0 2, C.dateFree ∧ C.reward (General.embed game) none = 3461/3840 := by
  refine ⟨control bit 1,fun _ _ _ _ _ _ _ _ _ ↦ rfl,?_⟩
  rw [control_reward]
  have h := value_eq bit 1
  rw [bit_loss] at h
  linarith

theorem three_attains :
    ∃ C : Controller 6 0 3, C.dateFree ∧ C.reward (General.embed game) none = 231/256 := by
  refine ⟨control three 0,fun _ _ _ _ _ _ _ _ _ ↦ rfl,?_⟩
  rw [control_reward]
  have h := value_eq three 0
  rw [three_loss] at h
  linarith

/-- Exact loss relative to the same instance's online optimum. -/
theorem reward_add_gap_le_online (C : Controller 6 0 2) :
    C.reward (General.embed game) none + 1/960 ≤ General.online (General.embed game) := by
  rw [online_eq]
  linarith only [bit_upper C]

end ProphetSeparation.Online.Six

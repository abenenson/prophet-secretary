module

public import ProphetSeparation.WidthBarrier.Upper
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# From joint controller obstructions to memory budgets

The scalar benchmark is a parameter. Only comparisons with the adaptive
target require the comparison hypothesis. Upper rates are unconditional.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open Finset Real

variable {n d k S : ℕ} {ε c : ℝ}

/-- Exact and approximate regimes both have at most twice the common scale
in the sufficient flag budget. -/
theorem flagBudget_le (he : 0 ≤ ε) (ht : 3 ≤ budgetScale n ε) :
    (flagBudget n ε : ℝ) ≤ 2 * budgetScale n ε := by
  rcases he.eq_or_lt with h | h
  · simp [flagBudget, budgetScale, ← h]
    linarith [(Nat.cast_nonneg (α := ℝ) n)]
  simp only [flagBudget, budgetScale, ite_eq_right h.ne', Nat.cast_min] at ht ⊢
  rcases le_total (n : ℝ) (1 / ε) with hn | hn
  · rw [min_eq_left hn]
    exact (min_le_left _ _).trans (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
  rw [min_eq_right hn] at ht ⊢
  refine (min_le_right _ _).trans ?_
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ 1 / (2 * ε) by positivity)
  have h2 : 1 / (2 * ε) = (1 / ε) / 2 := by ring
  linarith


private lemma clog_power (a : ℕ) : (2 : ℝ) ^ Nat.clog 2 (a+1) ≤ 2 * ((a : ℝ) + 1) := by
  by_cases h : a = 0
  · simp [h]
  have hp := Nat.pow_pred_clog_lt_self 2 (show 1 < a+1 by omega)
  have he : 0 < Nat.clog 2 (a+1) := Nat.lt_clog_iff_pow_lt (by decide : 1 < 2) |>.mpr
    (by simp; omega)
  have e : (Nat.clog 2 (a+1)).pred + 1 = Nat.clog 2 (a+1) := Nat.succ_pred_eq_of_pos he
  have hu : 2 ^ Nat.clog 2 (a+1) ≤ 2 * (a+1) := by
    calc
      _ = 2 * 2 ^ (Nat.clog 2 (a+1)).pred := by
        rw [mul_comm, ← pow_succ, e]
      _ ≤ _ := Nat.mul_le_mul_left _ hp.le
  exact_mod_cast hu

/-- The explicit counter budget is at most 3d times the binary logarithm
of the common scale, also at zero error. -/
theorem counterBudget_le (d : ℕ) (he : 0 ≤ ε) (ht : 3 ≤ budgetScale n ε) :
    ((d * Nat.clog 2 (flagBudget n ε + 1) : ℕ) : ℝ) ≤
      3 * d * logb 2 (budgetScale n ε) := by
  have hp := flagBudget_le he ht
  set t := budgetScale n ε
  have h : (2 : ℝ) ^ Nat.clog 2 (flagBudget n ε+1) ≤ t ^ 3 := by
    refine (clog_power _).trans ?_
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg t)]
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h
  rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num), mul_one] at hl
  norm_num at hl
  rw [Nat.cast_mul, mul_comm (3:ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

/-- A direct witness at linear flag cost and logarithmic bit cost, for
every class of at most d distinct laws. Both witnesses ignore dates. -/
theorem upper_rates (I : General.Instance n) (hn : 0 < n) (hI : LawTypes d I)
    (hp : 0 < General.prophet I) (he : 0 ≤ ε) (ht : 3 ≤ budgetScale n ε) :
    ∃ k b : ℕ, k ≤ 2 * budgetScale n ε ∧
      b ≤ 3 * d * logb 2 (budgetScale n ε) ∧
      (∃ C : Controller n k 1, C.dateFree ∧ C.flagsOnly ∧
        (c_adaptive - ε) * General.prophet I ≤ C.reward I none) ∧
      (∃ C : Controller n 0 (2 ^ b), C.dateFree ∧
        (c_adaptive - ε) * General.prophet I ≤ C.reward I none) :=
  ⟨_,_,flagBudget_le he ht,counterBudget_le d he ht,upper_budgets I hn hI hp he⟩

/-- Parameters fixed before the sizes or budgets are chosen. -/
structure HardParameters where
  Q : ℕ
  m₀ : ℕ
  α : ℝ
  β : ℝ
  c₀ : ℝ
  multiplier : 4 ≤ Q
  minimum : 4 ≤ m₀
  flags : α ∈ Set.Ioc (0 : ℝ) 1
  states : β ∈ Set.Ioc (0 : ℝ) 1
  gap : c₀ ∈ Set.Ioc (0 : ℝ) 1

/-- There is a finite instance with positive prophet value, a sure offer `s`
and populations of sizes `m,N`. For all `k ≤ K` and `0 < S ≤ W`, every controller
with those budgets earns at most `(c - loss) * prophet I`, even with dates and
the history of `s` for free. The seeded consequence is `Obstruction.seeded`. -/
def Obstruction (c : ℝ) (n m N : ℕ) (K W loss : ℝ) : Prop :=
  ∃ (I : Instance n) (s : Fin n), 0 < prophet I ∧ Populations (General.embed I) s m N ∧
    ∀ k S : ℕ, 0 < S → k ≤ K → S ≤ W → ∀ C : Controller n k S,
      C.reward (General.embed I) (some s) / prophet I ≤ c - loss

namespace HardParameters
variable (p : HardParameters)

/-- For every `m ≥ p.m₀` and `N ≥ p.Q*m`, there is an obstruction on
`1+m+N` labels with benchmark `c`, flag budget `p.α*m`, state budget `m^p.β`
and loss `p.c₀/m`. The parameters are common to all population sizes. -/
def HardFamily (c : ℝ) : Prop :=
  ∀ m N : ℕ, p.m₀ ≤ m → p.Q*m ≤ N →
    Obstruction c (1+m+N) m N (p.α*m) ((m:ℝ)^p.β) (p.c₀/m)

end HardParameters

private def restrictRecord (K : Finset (Fin n)) (a : Record n) : Record n :=
  fun i ↦ if i ∈ K then a i else (false,0,0,0)

private lemma restrict_measurable (K : Finset (Fin n)) : Measurable (restrictRecord K) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i ∈ K
  · simp only [restrictRecord, h, ↓reduceIte]
    exact measurable_pi_apply _
  simp only [restrictRecord, h, ↓reduceIte]
  exact measurable_const

private def ignoreFree (C : Controller n k S) : Controller n k S where
  K := C.K
  budget := C.budget
  init := C.init
  step r y a := C.step r y (restrictRecord C.K a)
  borel r y i b := by
    have h : Measurable (fun z : Record n × ℝ × ℝ ↦ (restrictRecord C.K z.1,z.2)) :=
      ((restrict_measurable C.K).comp measurable_fst).prodMk measurable_snd
    exact h (C.borel r y i b)

private lemma restrict_record (K D : Finset (Fin n)) (h : List (Timed n)) :
    restrictRecord K (record (K ∪ D) h) = record K h := by
  induction h with
  | nil => funext i; simp [restrictRecord, record]
  | cons p h ih =>
    obtain ⟨i,t,v⟩ := p
    funext j
    have he := congrFun ih j
    unfold restrictRecord at *
    simp only [record, mem_union]
    split_ifs <;> grind

/-- Any original controller can run unchanged when a free history is supplied.
The additional record is masked unless its label is also designated. -/
theorem ignore_free (C : Controller n k S) (free : Option (Fin n)) :
    ∃ D : Controller n k S, ∀ I, D.reward I free = C.reward I none := by
  have h (l : List (Timed n)) : (ignoreFree C).state free l = C.state none l := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨i,t,v⟩ := p
      rw [Controller.state, Controller.state, ih]
      simp only [ignoreFree, visible, restrict_record]
      simp
  refine ⟨ignoreFree C, fun I ↦ ?_⟩
  have hp : (ignoreFree C).policy free = C.policy none := by
    funext l i t v
    simp only [Controller.policy, h]
  rw [Controller.reward, Controller.reward, hp]

theorem Obstruction.bound {m N : ℕ} {K W loss : ℝ}
    (h : Obstruction c n m N K W loss) (hs : 0 < S) (hk : k ≤ K) (hw : S ≤ W) :
    memoryBound k S ≤ c - loss := by
  obtain ⟨I,s,hp,_,hr⟩ := h
  apply memoryBound_le (Nat.zero_le s.val |>.trans_lt s.isLt) I hp hs
  intro C
  obtain ⟨D,hD⟩ := ignore_free C (some s)
  rw [← hD]
  exact hr k S hs hk hw D


namespace HardParameters

variable (p : HardParameters)

private def jointSize (k S : ℕ) :=
  max p.m₀ (max ⌈(k:ℝ)/p.α⌉₊ ⌈(S:ℝ) ^ p.β⁻¹⌉₊)

private lemma jointSize_le (k S : ℕ) :
    (p.jointSize k S : ℝ) ≤ (p.m₀ + 2 + 1/p.α) * (1 + k + (S:ℝ)^p.β⁻¹) := by
  have ha := p.flags.1
  have hk : 0 ≤ (k:ℝ) := by positivity
  have hw : 0 ≤ (S:ℝ)^p.β⁻¹ := by positivity
  have hd : 0 ≤ 1/p.α := by positivity
  have h0 : 0 ≤ (p.m₀:ℝ) := by positivity
  have hu : ((p.m₀:ℝ) + 2 + 1/p.α) + k * (1/p.α) + (S:ℝ)^p.β⁻¹ ≤
      (p.m₀ + 2 + 1/p.α) * (1 + k + (S:ℝ)^p.β⁻¹) := by
    nlinarith only [mul_nonneg (add_nonneg h0 (by norm_num : (0:ℝ) ≤ 2)) hk,
      mul_nonneg (add_nonneg (add_nonneg h0 (by norm_num : (0:ℝ) ≤ 1)) hd) hw]
  refine le_trans ?_ hu
  simp only [jointSize, Nat.cast_max, max_le_iff]
  have h1 := Nat.ceil_lt_add_one (div_nonneg hk ha.le)
  have h2 := Nat.ceil_lt_add_one hw
  rw [show (k:ℝ) / p.α = k * (1/p.α) by ring] at h1 ⊢
  have := mul_nonneg hk hd
  constructor
  · linarith
  constructor <;> linarith

/-- Polynomial obstruction with the benchmark and the hard family separated
from the controller budgets. -/
theorem all_sizes (H : p.HardFamily c) (k S : ℕ) (hs : 0 < S) :
    memoryBound k S ≤ c - (p.c₀ / (p.m₀ + 2 + 1/p.α)) / (1 + k + (S:ℝ)^p.β⁻¹) := by
  have ha := p.flags.1
  have hb := p.states.1
  let m := p.jointSize k S
  have hm : p.m₀ ≤ m := le_max_left _ _
  have hm' : 0 < (m:ℝ) := by exact_mod_cast lt_of_lt_of_le (by linarith [p.minimum]) hm
  have hk : (k:ℝ) ≤ p.α*m := by
    have h : ⌈(k:ℝ)/p.α⌉₊ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr h))
  have hw : (S:ℝ) ≤ (m:ℝ)^p.β := by
    have h : ⌈(S:ℝ)^p.β⁻¹⌉₊ ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
    have h' := rpow_le_rpow (by positivity : 0 ≤ (S:ℝ)^p.β⁻¹)
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr h)) hb.le
    rwa [rpow_inv_rpow (by positivity) hb.ne'] at h'
  refine ((H m (p.Q*m) hm le_rfl).bound hs hk hw).trans (sub_le_sub_left ?_ _)
  rw [div_div]
  exact div_le_div_of_nonneg_left p.gap.1.le hm' (p.jointSize_le k S)

/-- One pair of constants works simultaneously for all numbers of writable
states and designated labels. -/
theorem joint_gap (H : p.HardFamily c) :
    ∃ c₂ r : ℝ, 0 < c₂ ∧ 0 < r ∧ ∀ k S : ℕ, 0 < S →
      memoryBound k S ≤ c - c₂ / (1 + k + (S:ℝ)^r) := by
  have ha := p.flags.1
  have hb := p.states.1
  have hc := p.gap.1
  exact ⟨_,_,by positivity,by positivity,p.all_sizes H⟩

/-- Comparison is required only for transfer to the adaptive benchmark. -/
theorem joint_gap_adaptive (H : p.HardFamily c) (Hcmp : c ≤ c_adaptive) :
    ∃ c₂ r : ℝ, 0 < c₂ ∧ 0 < r ∧ ∀ k S : ℕ, 0 < S →
      memoryBound k S ≤ c_adaptive - c₂ / (1 + k + (S:ℝ)^r) := by
  obtain ⟨a,r,ha,hr,h⟩ := p.joint_gap H
  exact ⟨a,r,ha,hr,fun k S hs ↦ (h k S hs).trans (sub_le_sub_right Hcmp _)⟩


/-- Strict gap at every fixed positive state budget, and reciprocal deficit
for designated histories alone. -/
theorem consequences (H : p.HardFamily c) :
    (∀ S : ℕ, 0 < S → memoryBound 0 S < c) ∧
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℕ, memoryBound k 1 ≤ c - a / (1 + k) := by
  obtain ⟨a,r,ha,_,h⟩ := p.joint_gap H
  refine ⟨fun S hs ↦ (h 0 S hs).trans_lt (sub_lt_self _ (by positivity)),
    a/2, by positivity, fun k ↦ ?_⟩
  refine (h k 1 (by decide)).trans (sub_le_sub_left ?_ _)
  rw [div_div, Nat.cast_one, one_rpow]
  exact div_le_div_of_nonneg_left ha.le (by positivity) (by linarith [(Nat.cast_nonneg (α := ℝ) k)])

theorem consequences_adaptive (H : p.HardFamily c) (Hcmp : c ≤ c_adaptive) :
    (∀ S : ℕ, 0 < S → memoryBound 0 S < c_adaptive) ∧
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℕ, memoryBound k 1 ≤ c_adaptive - a / (1 + k) := by
  obtain ⟨h,a,ha,hd⟩ := p.consequences H
  exact ⟨fun S hs ↦ (h S hs).trans_le Hcmp,a,ha,fun k ↦
    (hd k).trans (sub_le_sub_right Hcmp _)⟩

end HardParameters

end ProphetSeparation.WidthBarrier

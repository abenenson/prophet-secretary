module

public import ProphetSeparation.Flags.Padding
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite flag witnesses

On fixed finite laws only finitely many table entries matter. Maximizing
over the effective tables removes the padding error with no limiting
policy and keeps an explicit schedule in the conclusion.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Flags
open Finset
variable {n k : ℕ} (I : Instance n)

private def code (r : Rule n k) (j : Fin n) (F : Finset (Fin n)) (i : Fin n)
    (v : (I i).support) := r.test j F i v

private theorem reward_eq {r s : Rule n k} (hK : r.K = s.K) (h : code I r = code I s) :
    reward I r.policy = reward I s.policy := by
  suffices ∀ t S (l : History n), l.length+t = n →
      play I r.policy t S l = play I s.policy t S l from this n _ [] (by simp)
  intro t
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro S l hl
    rw [play,play,nextMean,nextMean]
    congr 1
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun v hv ↦ ?_
    have he : r.policy l i v = s.policy l i v := by
      unfold Rule.policy
      rw [hK]
      exact congrFun (congrFun (congrFun (congrFun h ⟨l.length,by omega⟩)
        (s.K \ remaining l)) i) ⟨v,hv⟩
    dsimp only
    rw [he,ih _ _ (by simp only [List.length_cons]; omega)]

private theorem best_schedule (K : Finset (Fin n)) (hK : K.card ≤ k) :
    ∃ d σ, ∀ e τ, reward I (scheduled I K hK e τ).policy ≤
      reward I (scheduled I K hK d σ).policy := by
  let table := fun p : ℕ × (ℕ → ℕ) ↦ scheduled I K hK p.1 p.2
  let c := fun p ↦ code I (table p)
  let pick := fun x : Set.range c ↦ x.property.choose
  let f := fun x ↦ reward I (table (pick x)).policy
  obtain ⟨x,h⟩ := Finite.exists_max f
  refine ⟨(pick x).1,(pick x).2,fun e τ ↦ ?_⟩
  let y : Set.range c := ⟨c (e,τ),(e,τ),rfl⟩
  refine le_trans (le_of_eq ?_) (h y)
  exact reward_eq I (r := scheduled I K hK e τ) (s := table (pick y)) rfl
    y.property.choose_spec.symm

theorem witness (K : Finset (Fin n)) (hK : K.card ≤ k) :
    ∃ d σ, c_adaptive * proxy I K ≤ reward I (scheduled I K hK d σ).policy := by
  obtain ⟨d,σ,hm⟩ := best_schedule I K hK
  refine ⟨d,σ,?_⟩
  by_contra! h
  obtain ⟨e,he⟩ := exists_nat_gt (errorCost I K /
    (c_adaptive * proxy I K - reward I (scheduled I K hK d σ).policy))
  obtain ⟨τ,hτ⟩ := padding_bound I K hK e
  have hc : K.card ≤ n := (card_le_univ K).trans_eq (Fintype.card_fin _)
  apply (div_lt_iff₀ (sub_pos.mpr h) |>.mp he).not_ge
  exact (mul_le_mul (Nat.cast_le.mpr (by omega)) (sub_le_sub_left (hm e τ) _)
    (sub_pos.mpr h).le (Nat.cast_nonneg _)).trans hτ

private theorem bound {p q a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : a*(p-q) ≤ b*q) : c_adaptive / (1+b/a) * p ≤ c_adaptive * q := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ c_nn
  field_simp
  linarith only [h]

/-- A deterministic scheduled rule attaining the quarter bound. -/
theorem exists_scheduled (hn : 0 < n) (hk : 0 < k) :
    ∃ (K : Finset (Fin n)) (hK : K.card ≤ k) (d : ℕ) (σ : ℕ → ℕ),
      c_adaptive / (1 + 1 / (4*(k:ℝ))) * prophet I ≤ reward I (scheduled I K hK d σ).policy := by
  obtain ⟨K,hK,h⟩ := (exists_proxy_bounds I k n 0 hn).1
  obtain ⟨d,σ,he⟩ := witness I K hK
  exact ⟨K,hK,d,σ,(bound (b := 1) (by positivity) zero_le_one (by rwa [one_mul])).trans he⟩

/-- A deterministic scheduled rule attaining the refined bound. -/
theorem exists_refined {m : ℕ} (hm : 1 ≤ m) (hk : m < k) :
    ∃ (K : Finset (Fin n)) (hK : K.card ≤ k) (d : ℕ) (σ : ℕ → ℕ),
      c_adaptive / (1 + (1 + 1/(m:ℝ)) / (8*((k:ℝ)-m))) * prophet I ≤
        reward I (scheduled I K hK d σ).policy := by
  obtain ⟨K,hK,h⟩ := (exists_proxy_bounds I k m (k-m) hm).2
  rw [Nat.add_sub_of_le hk.le] at hK
  obtain ⟨d,σ,he⟩ := witness I K hK
  rw [Nat.cast_sub hk.le] at h
  have ht : (m:ℝ) < k := Nat.cast_lt.mpr hk
  exact ⟨K,hK,d,σ,(bound (by positivity) (by positivity) h).trans he⟩

end ProphetSeparation.Flags

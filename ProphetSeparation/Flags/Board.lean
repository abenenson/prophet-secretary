module

public import ProphetSeparation.Flags.Selection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The interchangeable comparison game

A board includes genuine labels R and zero dummies. Its comparison law
draws each untracked offer independently from the same uniform mixture.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Flags
open Finset
variable {N : ℕ}

def blank : Law where
  support := {0}
  mass _ := 1
  value_nonneg := by simp
  mass_nonneg := by simp
  total := by simp

@[simp] theorem blank_mean (f : ℝ → ℝ) : blank.mean f = f 0 := by simp [Law.mean, blank]

theorem fixed_mean (L : Law) (c : ℝ) : L.mean (fun _ ↦ c) = c := by
  rw [Law.mean, ← sum_mul, L.total, one_mul]

def massAt (L : Law) (v : ℝ) := if v ∈ L.support then L.mass v else 0

private theorem sum_massAt (A : Instance N) (T : Finset (Fin N)) (f : ℝ → ℝ) :
    (∑ v ∈ T.biUnion (fun i ↦ (A i).support), (∑ i ∈ T, massAt (A i) v) * f v) =
      ∑ i ∈ T, (A i).mean f := by
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  unfold Law.mean
  rw [← sum_subset (show (A i).support ⊆ T.biUnion (fun j ↦ (A j).support) from
    fun _ hv ↦ mem_biUnion.mpr ⟨i,hi,hv⟩) (f := fun v ↦ massAt (A i) v * f v)
    (by intro v _ hv; simp [massAt,hv])]
  exact sum_congr rfl fun v hv ↦ by simp [massAt, hv]

def mixture (A : Instance N) (T : Finset (Fin N)) (ht : 0 < T.card) : Law where
  support := T.biUnion fun i ↦ (A i).support
  mass v := (∑ i ∈ T, massAt (A i) v) / T.card
  value_nonneg := by
    intro v hv
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    exact (A i).value_nonneg v hi
  mass_nonneg := by
    intro v _
    refine div_nonneg (sum_nonneg fun i _ ↦ ?_) (Nat.cast_nonneg _)
    unfold massAt
    split
    · exact (A i).mass_nonneg v ‹_›
    · exact le_rfl
  total := by
    have h := sum_massAt A T (fun _ ↦ 1)
    simp only [mul_one, fixed_mean, sum_const, nsmul_eq_mul] at h
    rw [← sum_div, h, div_self (by positivity)]

theorem mixture_mean (A : Instance N) (T : Finset (Fin N)) (ht : 0 < T.card) (f : ℝ → ℝ) :
    (mixture A T ht).mean f = (∑ i ∈ T, (A i).mean f) / T.card := by
  simp only [Law.mean,mixture,div_mul_eq_mul_div,← sum_div]
  exact congrArg (· / (T.card:ℝ)) (sum_massAt A T f)

structure Board (N : ℕ) where
  A : Instance N
  R : Finset (Fin N)
  K : Finset (Fin N)
  subset : K ⊆ R
  dummy : ∀ i, i ∉ R → A i = blank
  positive : 0 < (univ \ K).card

namespace Board
variable (b : Board N)

def L := univ \ b.K
def U := b.R \ b.K
def Q := mixture b.A b.L b.positive
def compare : Instance N := fun i ↦ if i ∈ b.K then b.A i else b.Q

theorem average (f : ℝ → ℝ) :
    b.Q.mean f = (∑ i ∈ b.L, (b.A i).mean f) / b.L.card :=
  mixture_mean _ _ _ _

theorem dominates : proxy b.A b.K ≤ prophet b.compare := by
  obtain ⟨a,h⟩ := Prices.exists_cover (fun i : Fin (N+N) ↦ Fin.append b.A b.compare i)
  have h₁ (i : Fin N) : ∀ v ∈ (b.A i).support, a.Covers v := by
    simpa using h (Fin.castAdd N i)
  have h₂ (i : Fin N) : ∀ v ∈ (b.compare i).support, a.Covers v := by
    simpa only [Fin.append_right] using h (Fin.natAdd N i)
  rw [a.proxy_sum _ h₁, a.prophet_sum _ h₂]
  refine sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_
    (a.width_nn (Nat.lt_succ_iff.mp (mem_range.mp hj)))
  let y := a.x j
  have hK : (∏ i ∈ b.K, (1-tail (b.compare i) y)) =
      ∏ i ∈ b.K, (1-tail (b.A i) y) := prod_congr rfl fun i hi ↦ by simp [compare,hi]
  have hL : (∑ i ∈ b.L, tail (b.compare i) y) = ∑ i ∈ b.L, tail (b.A i) y := by
    have ht (i) (hi : i ∈ b.L) : tail (b.compare i) y = tail b.Q y := by
      simp [compare, (mem_sdiff.mp hi).2]
    rw [sum_congr rfl ht, sum_const, nsmul_eq_mul, tail, b.average,
      mul_div_cancel₀ _ (show (b.L.card : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr b.positive.ne')]
    rfl
  unfold hit pooledHit
  apply sub_le_sub_left
  rw [← prod_sdiff (subset_univ b.K), hK, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ ↦ sub_nonneg.mpr (tail_mem _ _).2)
  exact (fail_le_exp (fun i ↦ tail (b.compare i) y) (fun i ↦ (tail_mem _ _).2) b.L).trans_eq
    (by rw [hL]; rfl)

/-- The state consists of the total left t and the retained labels still due.
The definition also gives nonnegative thresholds at unused states. -/
def V : ℕ → Finset (Fin N) → ℝ
  | 0, _ => 0
  | t+1, H => ((∑ i ∈ H, (b.A i).mean fun v ↦ max v (V t (H.erase i))) +
      ((t+1-H.card : ℕ) : ℝ) * b.Q.mean (fun v ↦ max v (V t H))) / ((t:ℝ)+1)

theorem V_nn (t : ℕ) (H : Finset (Fin N)) : 0 ≤ b.V t H := by
  have h (A : Law) (z : ℝ) : 0 ≤ A.mean (fun v ↦ max v z) := sum_nonneg fun v hv ↦
    mul_nonneg (A.mass_nonneg v hv) ((A.value_nonneg v hv).trans (le_max_left _ _))
  cases t
  · exact le_rfl
  · rw [V]
    exact div_nonneg (add_nonneg (sum_nonneg fun _ _ ↦ h _ _)
      (mul_nonneg (Nat.cast_nonneg _) (h _ _))) (by positivity)

theorem split_sum (S H : Finset (Fin N)) (f : Fin N → ℝ) :
    ∑ i ∈ S, f i = (∑ i ∈ S ∩ H, f i) + ∑ i ∈ S \ H, f i := by
  rw [← sum_sdiff (inter_subset_left (s₂ := H) (s₁ := S)) (f := f)]
  have he : S \ (S ∩ H) = S \ H := by ext; simp
  rw [he, add_comm]

theorem erase_inter (S H : Finset (Fin N)) (i : Fin N) :
    S.erase i ∩ H = (S ∩ H).erase i := by ext; simp

theorem bellman_eq (t : ℕ) (S : Finset (Fin N)) (hs : S.card = t) :
    bellman b.compare t S = b.V t (S ∩ b.K) := by
  induction t generalizing S with
  | zero => rfl
  | succ t ih =>
    rw [bellman, nextMean, V, split_sum S b.K, hs, Nat.cast_succ]
    congr 1
    have step (i) (hi : i ∈ S) : bellman b.compare t (S.erase i) =
        b.V t ((S ∩ b.K).erase i) := by
      rw [ih _ (by rw [card_erase_of_mem hi, hs]; rfl), erase_inter]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i hi ↦ ?_) ?_
    · obtain ⟨h,h'⟩ := mem_inter.mp hi
      simp only [step i h,compare,ite_eq_left h']
    · have hc : t+1-(S ∩ b.K).card = (S \ b.K).card := by
        have := card_sdiff_add_card_inter S b.K
        omega
      rw [hc, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun i hi ↦ ?_
      obtain ⟨h,h'⟩ := mem_sdiff.mp hi
      have hne : i ∉ S ∩ b.K := fun hm ↦ h' (mem_inter.mp hm).2
      simp only [step i h,compare,ite_eq_right h',erase_eq_of_notMem hne]

theorem online_eq : online b.compare = b.V N b.K := by
  rw [online,b.bellman_eq _ _ (by simp),univ_inter]

end Board
end ProphetSeparation.Flags

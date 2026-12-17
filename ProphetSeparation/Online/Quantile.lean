module

public import ProphetSeparation.Online.Suffix
public import ProphetSeparation.WidthBarrier.Counters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace ProphetSeparation.Online
open Finset

open Flags

open WidthBarrier

variable {n r : ℕ}

/-- Use equality of the measures, allowing different presentations of
a finite law (including zero-probability support points). -/
theorem same_mean {I : Instance n} {i j : Fin n}
    (h : (General.embed I).law i = (General.embed I).law j) (f : ℝ → ℝ) :
    (I i).mean f = (I j).mean f := by
  change General.atomic (I i) = General.atomic (I j) at h
  rw [← (General.atomic_represents (I i)).integral,
    ← (General.atomic_represents (I j)).integral,h]

namespace Scan
variable (I : Instance n)

def count (q : ℝ) := ∑ i, tail (I i) q
def hits (q : ℝ) := ∑ i, qual (I i) q
def named (η q : ℝ) := univ.filter fun i ↦ η^5*online I < gain (I i) q

theorem count_le (x : ℝ) : count I x ≤ hits I x := by
  refine sum_le_sum fun i _ ↦ sum_le_sum fun v hv ↦
    mul_le_mul_of_nonneg_left ?_ ((I i).mass_nonneg _ hv)
  dsimp
  split_ifs <;> first | exact le_rfl | exact zero_le_one | linarith

theorem hits_le (x : ℝ) : hits I x ≤ n := by
  exact (sum_le_sum fun i _ ↦ (qual_mem (I i) x).2).trans_eq (by simp)

theorem gain_cap {q A : ℝ} (hq : 0 ≤ q) (hA : 1 ≤ A) (h : count I q ≤ A) :
    ∑ i, gain (I i) q ≤ 4*A*online I := by
  have ho := online_nonneg I
  have he (i) : gain (I i) q ≤ gain (I i) (online I) + tail (I i) q * online I := by
    unfold gain tail Law.mean
    rw [sum_mul,← sum_add_distrib]
    refine sum_le_sum fun v hv ↦ ?_
    rw [mul_assoc,← mul_add]
    apply mul_le_mul_of_nonneg_left _ ((I i).mass_nonneg _ hv)
    dsimp
    split_ifs <;> simp [max_def] <;> split_ifs <;> linarith
  refine (sum_le_sum fun i _ ↦ he i).trans ?_
  rw [sum_add_distrib,← sum_mul]
  change _ + count I q * online I ≤ _
  linarith only [total_gain I,mul_le_mul_of_nonneg_right h ho,
    mul_le_mul_of_nonneg_right hA ho,ho]

theorem start (ho : 0 < online I) : count I (4*online I) ≤ 1 := by
  have he (i) : tail (I i) (4*online I) * online I ≤ gain (I i) (online I) := by
    unfold gain tail Law.mean
    rw [sum_mul]
    refine sum_le_sum fun v hv ↦ ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ((I i).mass_nonneg _ hv)
    dsimp
    split <;> linarith [le_max_left v (online I),le_max_right v (online I)]
  apply le_of_mul_le_mul_right _ ho
  rw [count,sum_mul,one_mul]
  exact (sum_le_sum fun i _ ↦ he i).trans (total_gain I)

theorem few {q A η : ℝ} (hη : 0 < η) (ho : 0 < online I)
    (h : ∑ i, gain (I i) q ≤ 4*A*online I) (hq : 0 ≤ q) :
    ((named I η q).card:ℝ) ≤ 4*A/η^5 := by
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ ho
  rw [mul_assoc,← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum fun i hi ↦ (mem_filter.mp hi).2.le).trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ ↦
    (gain_mem (I j) hq).1).trans h

theorem new_type {c : Fin n → Fin r}
    (hc : ∀ i j, c i = c j → (General.embed I).law i = (General.embed I).law j)
    {x y η : ℝ} (hxy : y ≤ x) (hlt : (named I η x).card < (named I η y).card) :
    ((named I η x).image c).card < ((named I η y).image c).card := by
  refine card_lt_card ⟨image_mono c ?_,?_⟩
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans_le (ganti _ hxy)⟩
  · obtain ⟨i,hi,hn⟩ := exists_mem_notMem_of_card_lt_card hlt
    intro he
    obtain ⟨j,hj,hc'⟩ := mem_image.mp (he (mem_image_of_mem c hi))
    have hg : gain (I j) x = gain (I i) x := same_mean (hc j i hc') _
    exact hn (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.trans_eq hg⟩)

/-- The least nonnegative price meeting the strict-tail budget exists
on the finite grid, including zero. -/
theorem quantile {A : ℝ} (ha : 1 ≤ A) (ho : 0 < online I) :
    ∃ q, 0 ≤ q ∧ count I q ≤ A ∧ ∀ x, 0 ≤ x → count I x ≤ A → q ≤ x := by
  classical
  let X := insert 0 (univ.biUnion fun i ↦ (I i).support)
  let B := X.filter fun x ↦ count I x ≤ A
  have round (x : ℝ) (hx : 0 ≤ x) (h : count I x ≤ A) : ∃ z ∈ B, z ≤ x := by
    let Y := X.filter (· ≤ x)
    have hn : Y.Nonempty := ⟨0,mem_filter.mpr ⟨mem_insert_self _ _,hx⟩⟩
    let z := Y.max' hn
    obtain ⟨hz,hzx⟩ := mem_filter.mp (Y.max'_mem hn)
    refine ⟨z,mem_filter.mpr ⟨hz,le_trans ?_ h⟩,hzx⟩
    refine sum_le_sum fun i _ ↦ sum_le_sum fun v hv ↦
      mul_le_mul_of_nonneg_left ?_ ((I i).mass_nonneg _ hv)
    have he (hh : v ≤ x) : v ≤ z := Y.le_max' _ (mem_filter.mpr
      ⟨mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,hv⟩),hh⟩)
    dsimp
    split_ifs <;> first | exact le_rfl | exact zero_le_one | grind
  obtain ⟨z,hz,_⟩ := round _ (by positivity) ((start I ho).trans ha)
  have hn : B.Nonempty := ⟨z,hz⟩
  obtain ⟨hx,he⟩ := mem_filter.mp (B.min'_mem hn)
  refine ⟨B.min' hn,?_,he,fun x h h' ↦ ?_⟩
  · rcases mem_insert.mp hx with h|h
    · exact h.ge
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (I i).value_nonneg _ hi
  · obtain ⟨y,hy,hyx⟩ := round x h h'
    exact (B.min'_le _ hy).trans hyx

end Scan

end ProphetSeparation.Online

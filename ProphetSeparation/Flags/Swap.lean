module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Swapping two untracked identities in finite random order
-/

@[expose] public noncomputable section
open Finset
namespace ProphetSeparation.Flags.Swap
variable {α : Type} [DecidableEq α]
variable (p : Finset α → α → ℝ) (g : Finset α → ℝ)

/-- Pay g at the arrival of i if still active. Each earlier j passes with probability p. -/
def hit (i : α) : ℕ → Finset α → ℝ
  | 0, _ => 0
  | n+1, S => if i ∈ S then
      (g S + ∑ j ∈ S.erase i, p S j * hit i n (S.erase j)) / S.card
    else 0

variable {p g} {i j : α}

theorem hit_mem (hp : ∀ S i, p S i ∈ Set.Icc (0:ℝ) 1)
    {b : ℝ} (hb : 0 ≤ b) (hg : ∀ S, g S ∈ Set.Icc 0 b)
    (i : α) (n : ℕ) (S : Finset α) : hit p g i n S ∈ Set.Icc 0 b := by
  induction n generalizing S with
  | zero => exact ⟨le_rfl,hb⟩
  | succ n ih =>
    rw [hit]
    split
    · rename_i hi
      have hs : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩)
      refine ⟨div_nonneg (add_nonneg (hg S).1 (sum_nonneg fun l _ =>
        mul_nonneg (hp S l).1 (ih _).1)) hs.le, (div_le_iff₀ hs).mpr ?_⟩
      have he := add_sum_erase S (fun _ => b) hi
      simp only [sum_const,nsmul_eq_mul] at he
      rw [mul_comm b, ← he]
      refine add_le_add (hg S).2 ?_
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun l _ => (mul_le_of_le_one_left (ih _).1 (hp S l).2).trans (ih _).2
    · exact ⟨le_rfl,hb⟩

/-- After deleting one of two labels, only the identity of the marked label differs. -/
theorem paired (hp : ∀ S : Finset α, i ∈ S → j ∈ S → ∀ l,
      p (S.erase i) l = p (S.erase j) l)
    (hg : ∀ S : Finset α, i ∈ S → j ∈ S → g (S.erase i) = g (S.erase j))
    (hne : i ≠ j) (n : ℕ) (S : Finset α) (hi : i ∈ S) (hj : j ∈ S) :
    hit p g j n (S.erase i) = hit p g i n (S.erase j) := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    rw [hit, hit, ite_eq_left (mem_erase.mpr ⟨hne.symm,hj⟩), ite_eq_left (mem_erase.mpr ⟨hne,hi⟩),
      hg S hi hj, card_erase_of_mem hi, card_erase_of_mem hj, erase_right_comm (a:=i) (b:=j)]
    congr 2
    apply sum_congr rfl
    intro l hl
    obtain ⟨hli,hlj,_⟩ := mem_erase.mp hl |>.imp_right mem_erase.mp
    rw [hp S hi hj, erase_right_comm (a:=i) (b:=l), erase_right_comm (a:=j) (b:=l)]
    rw [ih _ (mem_erase.mpr ⟨hli.symm,hi⟩) (mem_erase.mpr ⟨hlj.symm,hj⟩)]

theorem pair_bound (hp : ∀ S l, p S l ∈ Set.Icc (0:ℝ) 1)
    {b : ℝ} (hb : 0 ≤ b) (hg : ∀ S, g S ∈ Set.Icc 0 b)
    (hpass : ∀ S : Finset α, i ∈ S → j ∈ S → ∀ l,
      p (S.erase i) l = p (S.erase j) l)
    (hgain : ∀ S : Finset α, i ∈ S → j ∈ S → g (S.erase i) = g (S.erase j))
    {δ : ℝ} (hd : 0 ≤ δ) (hdom : ∀ S, p S i ≤ p S j + δ)
    (n : ℕ) (S : Finset α) (hi : i ∈ S) (hj : j ∈ S) :
    hit p g j n S ≤ hit p g i n S + δ * b / 2 := by
  have he : 0 ≤ δ * b / 2 := div_nonneg (mul_nonneg hd hb) (by norm_num)
  by_cases hne : i = j
  · exact hne ▸ le_add_of_nonneg_right he
  induction n generalizing S with
  | zero => exact le_add_of_nonneg_right he
  | succ n ih =>
    have hi' := mem_erase.mpr (show i ≠ j ∧ i ∈ S from ⟨hne,hi⟩)
    have hj' := mem_erase.mpr (show j ≠ i ∧ j ∈ S from ⟨Ne.symm hne,hj⟩)
    have hs : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩)
    have hsingle : p S i * hit p g j n (S.erase i) ≤
        p S j * hit p g i n (S.erase j) + δ*b := by
      rw [paired hpass hgain hne n S hi hj]
      have ht := hit_mem hp hb hg i n (S.erase j)
      apply (mul_le_mul_of_nonneg_right (hdom S) ht.1).trans
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.2 hd)
    have hsum : (∑ l ∈ (S.erase j).erase i, p S l * hit p g j n (S.erase l)) ≤
        ∑ l ∈ (S.erase j).erase i, (p S l * hit p g i n (S.erase l) + δ*b/2) := by
      apply sum_le_sum
      intro l hl
      obtain ⟨hli,hlj,_⟩ := mem_erase.mp hl |>.imp_right mem_erase.mp
      apply (mul_le_mul_of_nonneg_left (ih _ (mem_erase.mpr ⟨hli.symm,hi⟩)
        (mem_erase.mpr ⟨hlj.symm,hj⟩)) (hp S l).1).trans
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_of_le_one_left he (hp S l).2)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
    have hcard := add_sum_erase S (fun _ => δ*b/2) hj
    rw [← add_sum_erase _ _ hi',sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hcard
    rw [hit,hit,ite_eq_left hj,ite_eq_left hi,← add_sum_erase _ _ hi',
      ← add_sum_erase _ _ hj',erase_right_comm (a:=i) (b:=j), div_le_iff₀ hs,
      add_mul, div_mul_cancel₀ _ hs.ne', mul_comm (δ*b/2)]
    linarith only [hcard,hsingle,hsum]

theorem hit_step (p : Finset α → α → ℝ) (g : Finset α → ℝ) (i : α)
    (n : ℕ) (S : Finset α) :
    (S.card : ℝ) * hit p g i (n+1) S = (if i ∈ S then g S else 0) +
      ∑ l ∈ S, p S l * hit p g i n (S.erase l) := by
  have hz (T : Finset α) (h : i ∉ T) : hit p g i n T = 0 := by
    cases n <;> simp [hit,h]
  by_cases hi : i ∈ S
  · have hs : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩)).ne'
    rw [hit,ite_eq_left hi,mul_div_cancel₀ _ hs,ite_eq_left hi,
      ← add_sum_erase _ _ hi,hz _ (notMem_erase _ _),mul_zero,zero_add]
  · rw [hit,ite_eq_right hi,mul_zero,ite_eq_right hi,zero_add]
    exact (sum_eq_zero fun l _ => by
      rw [hz _ (fun h => hi (mem_of_mem_erase h)),mul_zero]).symm

variable (U L : Finset α) (gains : α → Finset α → ℝ) (pass : Finset α → α → ℝ)

def diff (n : ℕ) (S : Finset α) :=
  ∑ i ∈ U, ∑ j ∈ L, (hit pass (gains i) i n S - hit pass (gains i) j n S)

def drift (S : Finset α) :=
  ∑ i ∈ U, ∑ j ∈ L, ((if i ∈ S then gains i S else 0) - (if j ∈ S then gains i S else 0))

theorem diff_step (n : ℕ) (S : Finset α) :
    (S.card : ℝ) * diff U L gains pass (n+1) S = drift U L gains S +
      ∑ l ∈ S, pass S l * diff U L gains pass n (S.erase l) := by
  unfold diff drift
  simp only [mul_sum, mul_sub, hit_step]
  rw [sum_comm (s := S), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := S), ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_sub_distrib]
  ring

theorem unique_gap (gap : Finset α → ℝ) (h0 : gap ∅ = 0)
    (hstep : ∀ S : Finset α, S.Nonempty →
      (S.card : ℝ) * gap S = drift U L gains S +
        ∑ l ∈ S, pass S l * gap (S.erase l)) (S : Finset α) :
    gap S = diff U L gains pass S.card S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hs
    · simp [he,h0,diff,hit]
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr hs)
    apply mul_left_cancel₀ (Nat.cast_pos.mpr (card_pos.mpr hs) : (0:ℝ) < S.card).ne'
    rw [hstep S hs]
    conv_rhs => rhs; rw [hm]
    rw [diff_step]
    congr 1
    refine sum_congr rfl fun l hl => ?_
    rw [ih _ (erase_ssubset hl),card_erase_of_mem hl,hm,Nat.succ_sub_one]

/-- Abstract padded comparison. The gap is M times actual reward minus proxy value. -/
theorem flag_bound (gap : Finset α → ℝ) (h0 : gap ∅ = 0)
    (hstep : ∀ S : Finset α, S.Nonempty →
      (S.card : ℝ) * gap S = drift U L gains S +
        ∑ l ∈ S, pass S l * gap (S.erase l))
    (hp : ∀ S l, pass S l ∈ Set.Icc (0:ℝ) 1)
    (b : α → ℝ) (hb : ∀ i ∈ U, 0 ≤ b i)
    (hg : ∀ i ∈ U, ∀ S, gains i S ∈ Set.Icc 0 (b i))
    (hpass : ∀ i ∈ U, ∀ j ∈ L, ∀ S : Finset α, i ∈ S → j ∈ S → ∀ l,
      pass (S.erase i) l = pass (S.erase j) l)
    (hgain : ∀ i ∈ U, ∀ j ∈ L, ∀ S : Finset α, i ∈ S → j ∈ S →
      gains i (S.erase i) = gains i (S.erase j))
    (hdummy : ∀ j ∈ L, j ∉ U → ∀ S, pass S j = 1)
    (hu : U ⊆ L) (S : Finset α) (hs : L ⊆ S) :
    -(∑ i ∈ U, ((U.card - 1 : ℕ) : ℝ) * (b i / 2)) ≤ gap S := by
  rw [unique_gap U L gains pass gap h0 hstep, diff, ← Finset.sum_neg_distrib]
  refine sum_le_sum fun i hi => ?_
  have herase : U.erase i ⊆ L := (erase_subset _ _).trans hu
  rw [← card_erase_of_mem hi, ← nsmul_eq_mul, ← sum_const, ← Finset.sum_neg_distrib]
  apply le_trans _ (le_of_eq (sum_sdiff herase))
  refine le_add_of_nonneg_of_le (sum_nonneg fun j hj => ?_) (sum_le_sum fun j hj => ?_)
  · obtain ⟨hjl,hje⟩ := mem_sdiff.mp hj
    by_cases h : j = i
    · simp [h]
    have hju : j ∉ U := fun hh => hje (mem_erase.mpr ⟨h,hh⟩)
    have hdom : ∀ T, pass T i ≤ pass T j + 0 := fun T => by
      rw [hdummy j hjl hju,add_zero]; exact (hp T i).2
    have hle := pair_bound hp (hb i hi) (hg i hi) (hpass i hi j hjl)
      (hgain i hi j hjl) le_rfl hdom S.card S (hs (hu hi)) (hs hjl)
    rw [zero_mul,zero_div,add_zero] at hle
    exact sub_nonneg.mpr hle
  · have hjl := herase hj
    have hdom : ∀ T, pass T i ≤ pass T j + 1 := fun T =>
      (hp T i).2.trans (le_add_of_nonneg_left (hp T j).1)
    have hle := pair_bound hp (hb i hi) (hg i hi) (hpass i hi j hjl)
      (hgain i hi j hjl) zero_le_one hdom S.card S (hs (hu hi)) (hs hjl)
    rw [one_mul] at hle
    linarith only [hle]

theorem drift_eq (S : Finset α) :
    drift U L gains S = (L.card : ℝ) * (∑ i ∈ S ∩ U, gains i S) -
      ((S ∩ L).card : ℝ) * ∑ i ∈ U, gains i S := by
  unfold drift
  simp only [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter,
    sum_const, nsmul_eq_mul]
  rw [← mul_sum,inter_comm S U,inter_comm S L]
  congr 1
  rw [← filter_mem_eq_inter, sum_filter, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [hi]

/-- W is the value of the tested padded game. V is the proxy Bellman value.
The common term includes the retained-label option and light-slot continuation. -/
theorem residual (W V : Finset α → ℝ) (cash common : Finset α → α → ℝ)
    (S : Finset α)
    (hw : (S.card : ℝ) * W S =
      ∑ j ∈ S, (cash S j + pass S j * W (S.erase j)))
    (hv : (L.card : ℝ) * (S.card * V S) =
      L.card * (∑ j ∈ S, common S j) + (S ∩ L).card * (∑ i ∈ U, gains i S))
    (hact : ∀ j ∈ S, cash S j + pass S j * V (S.erase j) =
      common S j + (if j ∈ U then gains j S else 0)) :
    (S.card : ℝ) * (L.card * (W S - V S)) = drift U L gains S +
        ∑ j ∈ S, pass S j * (L.card * (W (S.erase j) - V (S.erase j))) := by
  have he : (S.card : ℝ) * W S = (∑ j ∈ S, common S j) +
      (∑ j ∈ S ∩ U, gains j S) +
      ∑ j ∈ S, pass S j * (W (S.erase j) - V (S.erase j)) := by
    rw [hw, ← filter_mem_eq_inter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [← hact j hj]
    ring
  have hs : (∑ j ∈ S, pass S j * (L.card * (W (S.erase j) - V (S.erase j)))) =
      (L.card : ℝ) * (∑ j ∈ S, pass S j * (W (S.erase j) - V (S.erase j))) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [hs, drift_eq]
  linarith only [hv,congrArg (fun z : ℝ => (L.card : ℝ) * z) he]

end ProphetSeparation.Flags.Swap

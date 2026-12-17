module

public import ProphetSeparation.Flags.Board
import ProphetSeparation.Flags.Swap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Testing the comparison thresholds on the original offers

The real-offer step is affine in the vector of continuation rewards.
Keeping the dummy count separate makes it possible to remove the padding
with one schedule for all hidden states.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Flags
open Finset

def pay (L : Law) (v : ℝ) := L.mean fun x ↦ if v < x then x else 0
def pass (L : Law) (v : ℝ) := L.mean fun x ↦ if v < x then 0 else 1
def gain (L : Law) (v : ℝ) := L.mean fun x ↦ max x v - v

theorem test_mean (L : Law) (v z : ℝ) :
    pay L v + pass L v * z = L.mean (fun x ↦ if v < x then x else z) := by
  unfold pay pass Law.mean
  rw [sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun x _ ↦ by dsimp only; split <;> simp

theorem max_pay (L : Law) (v : ℝ) :
    pay L v + pass L v * v = L.mean (fun x ↦ max x v) := by
  rw [test_mean]
  exact sum_congr rfl fun x _ ↦ by dsimp only; split <;> simp [max_def] <;> grind

theorem max_gain (L : Law) (v : ℝ) :
    L.mean (fun x ↦ max x v) = v + gain L v := by
  have he := fixed_mean L v
  unfold gain Law.mean
  simp_rw [mul_sub, sum_sub_distrib]
  unfold Law.mean at he
  linarith only [he]

theorem pass_mem (L : Law) (v : ℝ) : pass L v ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sum_nonneg fun x hx ↦ mul_nonneg (L.mass_nonneg _ hx) (by dsimp only; split <;> simp), ?_⟩
  exact (sum_le_sum fun x hx ↦ mul_le_of_le_one_right (L.mass_nonneg x hx)
    (show (if v < x then (0:ℝ) else 1) ≤ 1 by split <;> simp)).trans_eq L.total

theorem gain_mem (L : Law) {v : ℝ} (hv : 0 ≤ v) :
    gain L v ∈ Set.Icc 0 (L.mean id) := by
  refine ⟨sum_nonneg fun x hx ↦ mul_nonneg (L.mass_nonneg _ hx)
    (sub_nonneg.mpr (le_max_right _ _)), ?_⟩
  exact sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add.mpr (max_le (le_add_of_nonneg_right hv)
      (le_add_of_nonneg_left (L.value_nonneg x hx)))) (L.mass_nonneg x hx)

namespace Board
variable {N : ℕ} (b : Board N)

def quote (t : ℕ) (H : Finset (Fin N)) (i : Fin N) := b.V (t-1) ((H ∩ b.K).erase i)
def gate (t : ℕ) (H : Finset (Fin N)) (i : Fin N) := pass (b.A i) (b.quote t H i)
def cash (t : ℕ) (H : Finset (Fin N)) (i : Fin N) := pay (b.A i) (b.quote t H i)

abbrev Vec (N : ℕ) := Finset (Fin N) → ℝ

def realSum (t : ℕ) (Z : Vec N) (H : Finset (Fin N)) :=
  ∑ i ∈ H, (b.cash t H i + b.gate t H i * Z (H.erase i))

def W : ℕ → Vec N
  | 0, _ => 0
  | t+1, H => (b.realSum (t+1) (W t) H + ((t+1-H.card : ℕ) : ℝ) * W t H) / ((t:ℝ)+1)

def tested (S : Finset (Fin N)) := b.W S.card (S ∩ b.R)
def opt (S : Finset (Fin N)) := b.V S.card (S ∩ b.K)
def reject (S : Finset (Fin N)) := b.gate S.card S
def money (S : Finset (Fin N)) := b.cash S.card S

theorem dummy_pass (i : Fin N) (hi : i ∉ b.R) (S : Finset (Fin N)) :
    b.money S i = 0 ∧ b.reject S i = 1 := by
  have hn : 0 ≤ b.quote S.card S i := b.V_nn _ _
  simp [money,cash,reject,gate,b.dummy i hi,pay,pass,hn.not_gt]

theorem tested_step (S : Finset (Fin N)) (hs : S.Nonempty) :
    (S.card:ℝ) * b.tested S = ∑ i ∈ S, (b.money S i + b.reject S i * b.tested (S.erase i)) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hs).ne'
  have he (i) (hi : i ∈ S) : b.tested (S.erase i) = b.W t ((S ∩ b.R).erase i) := by
    rw [tested, card_erase_of_mem hi,ht,erase_inter]; rfl
  have hr : S ∩ b.R ∩ b.K = S ∩ b.K := by rw [inter_assoc, inter_eq_right.mpr b.subset]
  rw [split_sum S b.R, tested, ht, W, Nat.cast_succ, mul_div_cancel₀ _ (by positivity)]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi ↦ ?_) ?_
  · rw [he _ (mem_inter.mp hi).1]
    simp only [money, reject, cash, gate, quote, hr, ht]
  · have hc : t+1-(S ∩ b.R).card = (S \ b.R).card := by
      have := card_sdiff_add_card_inter S b.R
      omega
    rw [hc, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun i hi ↦ ?_
    obtain ⟨h,h'⟩ := mem_sdiff.mp hi
    obtain ⟨hm,hp⟩ := b.dummy_pass i h' S
    have hne : i ∉ S ∩ b.R := fun h ↦ h' (mem_inter.mp h).2
    rw [hm,hp,he i h,erase_eq_of_notMem hne,one_mul,zero_add]

def price (S : Finset (Fin N)) := b.V (S.card-1) (S ∩ b.K)
def gains (i : Fin N) (S : Finset (Fin N)) := gain (b.A i) (b.price S)
def common (S : Finset (Fin N)) (i : Fin N) :=
  if i ∈ b.K then (b.A i).mean (fun v ↦ max v (b.quote S.card S i)) else b.price S

theorem opt_erase (S : Finset (Fin N)) (i : Fin N) (hi : i ∈ S) :
    b.opt (S.erase i) = b.quote S.card S i := by
  rw [opt, card_erase_of_mem hi, erase_inter]; rfl

theorem light_price (S : Finset (Fin N)) (i : Fin N) (hi : i ∉ b.K) :
    b.quote S.card S i = b.price S := by
  rw [quote, erase_eq_of_notMem (show i ∉ S ∩ b.K from fun h ↦ hi (mem_inter.mp h).2)]
  rfl

theorem credit (S : Finset (Fin N)) (i : Fin N) (hi : i ∈ S) :
    b.money S i + b.reject S i * b.opt (S.erase i) =
      b.common S i + (if i ∈ b.U then b.gains i S else 0) := by
  rw [b.opt_erase _ _ hi, money,reject,cash,gate,max_pay]
  by_cases h : i ∈ b.K
  · simp [common,h,U]
  rw [b.light_price S i h, max_gain]
  by_cases hr : i ∈ b.R
  · simp [common,h,U,hr,gains]
  · have hn : 0 ≤ b.price S := b.V_nn _ _
    simp [common,h,U,hr,b.dummy i hr,gain,hn]

theorem mix_gain (S : Finset (Fin N)) :
    (b.L.card:ℝ) * gain b.Q (b.price S) = ∑ i ∈ b.U, b.gains i S := by
  have hu : b.U ⊆ b.L := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
  rw [gain, b.average, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr b.positive.ne')]
  symm
  apply sum_subset hu
  intro i hi hn
  have hr : i ∉ b.R := fun h ↦ hn (mem_sdiff.mpr ⟨h,(mem_sdiff.mp hi).2⟩)
  have hp : 0 ≤ b.price S := b.V_nn _ _
  simp [gains,gain,b.dummy i hr,hp]

theorem opt_step (S : Finset (Fin N)) (hs : S.Nonempty) :
    (b.L.card:ℝ) * (S.card * b.opt S) =
      b.L.card * (∑ i ∈ S, b.common S i) + (S ∩ b.L).card * (∑ i ∈ b.U, b.gains i S) := by
  have he : (S.card:ℝ) * b.opt S = ∑ i ∈ S,
      (b.compare i).mean (fun v ↦ max v (b.opt (S.erase i))) := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hs).ne'
    unfold opt
    rw [← b.bellman_eq _ _ rfl,ht,bellman,nextMean,Nat.cast_succ,ht,Nat.cast_succ,
      mul_div_cancel₀ _ (by positivity)]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [b.bellman_eq t _ (by rw [card_erase_of_mem hi,ht]; rfl),card_erase_of_mem hi,ht]
    rfl
  have he' : (S.card:ℝ) * b.opt S = (∑ i ∈ S, b.common S i) +
      (S ∩ b.L).card * gain b.Q (b.price S) := by
    rw [he, ← nsmul_eq_mul, ← sum_const, ← filter_mem_eq_inter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [b.opt_erase S i hi]
    by_cases h : i ∈ b.K
    · simp [compare, common, L, h]
    · simp [compare, common, L, h, b.light_price S i h, max_gain]
  rw [he', mul_add, mul_left_comm _ _ (gain _ _), b.mix_gain]

theorem light_erase {i j : Fin N} (hi : i ∈ b.U) (hj : j ∈ b.L)
    {S : Finset (Fin N)} (hi' : i ∈ S) (hj' : j ∈ S) :
    (S.erase i).card = (S.erase j).card ∧ S.erase i ∩ b.K = S.erase j ∩ b.K := by
  have h₁ : i ∉ S ∩ b.K := fun h ↦ (mem_sdiff.mp hi).2 (mem_inter.mp h).2
  have h₂ : j ∉ S ∩ b.K := fun h ↦ (mem_sdiff.mp hj).2 (mem_inter.mp h).2
  rw [card_erase_of_mem hi',card_erase_of_mem hj',erase_inter,erase_inter,
    erase_eq_of_notMem h₁,erase_eq_of_notMem h₂]
  exact ⟨rfl,rfl⟩

/-- The numerator of the error involves only genuine omitted labels. -/
def cost : ℝ := ∑ i ∈ b.U, (↑(b.U.card-1) : ℝ) * ((b.A i).mean id / 2)

/-- The comparison thresholds lose at most cost divided by the size of the
light pool when tested against the original laws in random padded order. -/
theorem comparison : -b.cost ≤ b.L.card * (b.W N b.R - online b.compare) := by
  have hu : b.U ⊆ b.L := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
  let gap (S : Finset (Fin N)) := (b.L.card:ℝ) * (b.tested S - b.opt S)
  have h : -b.cost ≤ gap univ := by
    refine Swap.flag_bound b.U b.L b.gains b.reject gap ?_ ?_ ?_
      (fun i ↦ (b.A i).mean id) ?_ ?_ ?_ ?_ ?_ hu _ (subset_univ _)
    · simp [gap,tested,opt,W,V]
    · intro S hs
      exact Swap.residual b.U b.L b.gains b.reject b.tested b.opt b.money b.common S
        (b.tested_step S hs) (b.opt_step S hs) (b.credit S)
    · exact fun _ _ ↦ pass_mem _ _
    · exact fun i _ ↦ sum_nonneg fun v hv ↦ mul_nonneg ((b.A i).mass_nonneg v hv)
        ((b.A i).value_nonneg v hv)
    · exact fun i _ S ↦ gain_mem _ (b.V_nn _ _)
    · intro i hi j hj S h₁ h₂ l
      obtain ⟨hc,he⟩ := b.light_erase hi hj h₁ h₂
      simp only [reject,gate,quote,hc,he]
    · intro i hi j hj S h₁ h₂
      obtain ⟨hc,he⟩ := b.light_erase hi hj h₁ h₂
      simp only [gains,price,hc,he]
    · intro j hj hn S
      exact (b.dummy_pass j (fun h ↦ hn (mem_sdiff.mpr ⟨h,(mem_sdiff.mp hj).2⟩)) S).2
  simpa [b.online_eq,gap,tested,opt] using h

end Board
end ProphetSeparation.Flags

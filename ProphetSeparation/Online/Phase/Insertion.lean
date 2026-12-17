module

public import ProphetSeparation.Online.Phase.Residual
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace ProphetSeparation.Online
open Finset PolyMemory
open scoped BigOperators

namespace Phase


variable {α : Type} [DecidableEq α] {P : Finset α}

def insertMean (P : Finset α) (f : Finset α → ℝ) :=
  (∑ r ∈ range (P.card+1), 𝔼 S ∈ P.powersetCard r, f S) / (P.card+1:ℝ)

theorem insert_step (P : Finset α) (f : Finset α → ℝ) :
    ((P.card:ℝ)+1) * insertMean P f = f P + ∑ i ∈ P, insertMean (P.erase i) f := by
  rw [insertMean,mul_div_cancel₀ _ (by positivity),sum_range_succ,powersetCard_self,
    expect_singleton,add_comm]
  congr 1
  rcases P.eq_empty_or_nonempty with rfl|hp
  · simp
  have ho : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hp.card_pos
  rw [← card_mul_expect P]
  have he (i) (hi : i ∈ P) : insertMean (P.erase i) f =
      (∑ r ∈ range P.card, 𝔼 R ∈ (P.erase i).powersetCard r, f R)/(P.card:ℝ) := by
    rw [insertMean,card_erase_add_one hi,← Nat.cast_succ,Nat.succ_eq_add_one,card_erase_add_one hi]
  rw [expect_congr rfl he,← expect_div,mul_div_cancel₀ _ ho.ne',expect_sum_comm]
  exact sum_congr rfl fun _ h ↦ (outside_sample (mem_range.mp h) _).symm

theorem nested {k r : ℕ} (hr : r ≤ k) (hk : k ≤ P.card) (f : Finset α → ℝ) :
    (𝔼 S ∈ P.powersetCard k, 𝔼 R ∈ S.powersetCard r, f R) =
      𝔼 R ∈ P.powersetCard r, f R := by
  induction k,hr using Nat.le_induction with
  | base =>
    exact expect_congr rfl fun S h ↦ by
      rw [← (mem_powersetCard.mp h).2,powersetCard_self,expect_singleton]
  | succ k hr ih =>
    rw [← ih (by omega),← shrink hk]
    exact expect_congr rfl fun S hs ↦ (outside_sample
      (k := r) (P := S) (by rw [(mem_powersetCard.mp hs).2]; omega) f).symm

namespace Market
variable {n : ℕ} (m : Market n)

private theorem common (P : Finset (Fin n)) (i : Fin n) (hi : i ∉ P) :
    (P.card+1:ℝ)*m.V (insert i P) =
      m.step i (m.V P) + ∑ l ∈ P, m.step l (m.V (insert i (P.erase l))) := by
  have h := congrArg (fun v ↦ ((insert i P).card:ℝ)*v) (m.bell_eq (insert i P))
  dsimp only [bell,down] at h
  rw [card_mul_expect,sum_insert hi,card_insert_of_notMem hi,Nat.cast_succ] at h
  rw [← h, update, erase_insert hi]
  congr 1
  exact sum_congr rfl fun j hj ↦ by
    rw [update,erase_insert_of_ne (show i ≠ j by rintro rfl; contradiction)]

private theorem virtual (P : Finset (Fin n)) :
    (P.card+1:ℝ)*m.V P = m.V P + ∑ l ∈ P, m.step l (m.V (P.erase l)) := by
  rw [add_mul,one_mul,add_comm]
  exact congrArg (m.V P + ·) (by rw [← m.bell_eq P,bell,down,card_mul_expect]; rfl)

private theorem contract {x y b : ℝ} (i : Fin n) (hb : 0 ≤ b) (h : x-y ≤ b) :
    m.step i x - m.step i y ≤ b := by
  rcases le_total x y with hl|hl
  · exact (sub_nonpos.mpr (m.mono i hl)).trans hb
  · unfold step
    linarith only [h,m.anti i hl]

private theorem inn {f : Finset (Fin n) → ℝ} (hf : ∀ S, 0 ≤ f S) (P) :
    0 ≤ insertMean P f := by
  apply div_nonneg _ (by positivity)
  exact sum_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ hf _

theorem marginal (P : Finset (Fin n)) (i : Fin n) (hi : i ∉ P) :
    m.V (insert i P) - m.V P ≤ insertMean P (fun S ↦ m.G i (m.V S)) := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < P.card+1 by positivity)
    rw [mul_sub,common _ _ _ hi,virtual,insert_step,add_sub_add_comm,← sum_sub_distrib]
    apply add_le_add
    · rw [step]; linarith
    · exact sum_le_sum fun j hj ↦ m.contract _ (inn (fun S ↦ (m.G_mem i (m.val_mem S).1).1) _)
        (ih _ (erase_ssubset hj) (fun he ↦ hi (mem_of_mem_erase he)))

def gap (i j : Fin n) (S : Finset (Fin n)) := max (m.G i (m.V S)-m.G j (m.V S)) 0

/-- Compare two distinguished labels by conditioning on the rank of
their common slot. At every other step the Bellman map is nonexpansive. -/
theorem interchange (P : Finset (Fin n)) (i j : Fin n) (hi : i ∉ P) (hj : j ∉ P) :
    m.V (insert i P) - m.V (insert j P) ≤ insertMean P (m.gap i j) := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < P.card+1 by positivity)
    rw [mul_sub,common _ _ _ hi,common _ _ _ hj,insert_step,add_sub_add_comm,← sum_sub_distrib]
    apply add_le_add
    · unfold step gap
      rw [add_sub_add_left_eq_sub]
      exact le_max_left _ _
    · exact sum_le_sum fun l hl ↦ m.contract _ (inn (fun S ↦ le_max_right _ _) _)
        (ih _ (erase_ssubset hl) (fun h ↦ hi (mem_of_mem_erase h)) (fun h ↦ hj (mem_of_mem_erase h)))


def avg (e : ℕ) := 𝔼 S ∈ slice (Fin n) e, m.V S
def inc (r : ℕ) := m.avg (r+1) - m.avg r

theorem increment {r : ℕ} (hr : r < n) :
    m.inc r = 𝔼 i, 𝔼 R ∈ (univ.erase i).powersetCard r, m.G i (m.V R) := by
  have h : r < (univ : Finset (Fin n)).card := by simpa
  have he (i : Fin n) (R : Finset (Fin n)) (hi : R ∈ (univ.erase i).powersetCard r) :
      m.G i (m.V R) = m.extra m.V (insert i R) i := by
    rw [extra,erase_insert (show i ∉ R from fun hi' ↦ notMem_erase _ _
      ((mem_powersetCard.mp hi).1 hi'))]
  rw [expect_congr rfl (fun i _ ↦ expect_congr rfl (he i)),marked univ r (m.extra m.V)]
  change m.inc r = 𝔼 S ∈ slice (Fin n) (r+1), down (m.extra m.V) S
  have hf (S : Finset (Fin n)) : m.V S = down (liftChild m.V) S + down (m.extra m.V) S :=
    (m.bell_eq S).symm.trans (m.split_bell S)
  rw [inc,avg,avg,expect_congr rfl (fun S _ ↦ hf S),expect_add_distrib,shrink_all (by simpa)]
  ring

/-- Charge only insertion ranks with at least c subsequent labels. -/
def charge (c : ℕ) (S : Finset (Fin n)) (i : Fin n) :=
  (∑ r ∈ Ico c S.card, 𝔼 R ∈ (S.erase i).powersetCard r, m.G i (m.V R)) / (S.card:ℝ)

theorem charge_nn (c S i) : 0 ≤ m.charge c S i :=
  div_nonneg (sum_nonneg fun _ _ ↦ expect_nonneg fun R _ ↦ (m.G_mem i (m.val_mem R).1).1)
    (Nat.cast_nonneg _)

theorem drop_bound {c : ℕ} {S : Finset (Fin n)} (hc : c ≤ S.card)
    {i} (hi : i ∈ S) : m.drop S i ≤ m.charge c S i + (c:ℝ)/S.card := by
  have h := m.marginal (S.erase i) i (notMem_erase _ _)
  rw [insert_erase hi,insertMean,card_erase_add_one hi,← Nat.cast_succ,Nat.succ_eq_add_one,
    card_erase_add_one hi,← sum_range_add_sum_Ico _ hc] at h
  refine h.trans ?_
  rw [charge,← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [add_comm]
  apply add_le_add le_rfl
  refine le_trans (sum_le_sum ?_) (show (∑ _ ∈ range c, (1:ℝ)) ≤ c by simp)
  intro r hr
  have hn := powersetCard_nonempty.mpr (show r ≤ (S.erase i).card by
    rw [card_erase_of_mem hi]; have := mem_range.mp hr;omega)
  exact (expect_le_expect fun R _ ↦ (m.G_mem i (m.val_mem R).1).2).trans_eq (expect_const hn _)

theorem charges {e c : ℕ} (he : 0 < e) (hn : e ≤ n) (hc : c ≤ e) :
    (𝔼 S ∈ slice (Fin n) e, ∑ i ∈ S, m.charge c S i) = m.avg e - m.avg c := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  let f (i : Fin n) (P : Finset (Fin n)) :=
    ∑ r ∈ Ico c (k+1), 𝔼 R ∈ P.powersetCard r, m.G i (m.V R)
  have h (S) (hs : S ∈ slice (Fin n) (k+1)) :
      (∑ i ∈ S, m.charge c S i) = 𝔼 i ∈ S, f i (S.erase i) := by
    simp only [charge,f,← sum_div,mem_slice.mp hs]
    rw [expect_eq_sum_div_card,mem_slice.mp hs]
  rw [expect_congr rfl h]
  unfold slice
  rw [← marked univ k (fun S i ↦ f i (S.erase i))]
  have hh (i : Fin n) (R : Finset (Fin n)) (hR : R ∈ (univ.erase i).powersetCard k) :
      f i ((insert i R).erase i) = f i R :=
    by rw [erase_insert (show i ∉ R from fun hi ↦ notMem_erase _ _
      ((mem_powersetCard.mp hR).1 hi))]
  rw [expect_congr rfl (fun i _ ↦ expect_congr rfl (hh i))]
  unfold f
  simp_rw [expect_sum_comm]
  rw [← sum_Ico_sub m.avg hc]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [← inc,increment _ ((mem_Ico.mp hr).2.trans_le hn)]
  refine expect_congr rfl fun i _ ↦ nested (Nat.le_of_lt_succ (mem_Ico.mp hr).2) ?_ _
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega

end Market

end Phase

end ProphetSeparation.Online

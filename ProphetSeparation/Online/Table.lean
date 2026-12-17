module

public import ProphetSeparation.Online.Reserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace ProphetSeparation.Online
open Finset

open Flags

namespace Market
variable {n : ℕ} (m : Market n)

open Scan
variable {η : ℝ}

/-- Both comparisons use the same fallback and the same designated
labels. A zero-sized light population is allowed. -/
theorem payoff {k : ℕ} (K : Finset (Fin n)) (hk : K.card ≤ k)
    (hK : m.L = univ \ K) (h : 0 < η) (he : η ≤ 1/100)
    (ha : ∀ i ∈ m.L, gain (m.I i) m.q ≤ η^5*online m.I)
    (ht : m.total (η^5*online m.I) m.L.card ≤ 6*η*online m.I)
    (hq : m.q ≤ 4*online m.I)
    (hs : m.q ≤ η*online m.I ∨ target η K.card ≤ hits m.I (m.q-η*online m.I)) :
    ∃ b t, (1-100*η)*online m.I ≤ reward m.I (m.rule K hk b t).policy := by
  obtain ⟨b,hb,hl,hw,t,hp,hcost⟩ := m.parameters K hK h he hq hs
  refine ⟨b,t,?_⟩
  let H := m.L.card
  let o := online m.I
  have ho : 0 ≤ o := online_nonneg _
  have hη : 0 ≤ 1-η := by linarith
  have hτ : 0 ≤ η^5*online m.I := mul_nonneg (by positivity) ho
  have hu : o ≤ m.F true K H m.L := by
    have heq : K ∪ m.L = univ := by rw [hK]; ext; simp
    have hd : Disjoint K m.L := by
      rw [hK]
      exact disjoint_left.mpr fun _ h1 h2 ↦ (mem_sdiff.mp h2).2 h1
    have hx := m.upper K m.L hd
    rw [heq,bestOf,card_univ,Fintype.card_fin] at hx
    exact hx
  have h₁ : (1-6*η)*o ≤ m.W K H := by
    have h₀ := (abs_le.mp ((m.compare hτ ha true K le_rfl).trans ht)).2
    change m.F true K H m.L - m.W K H ≤ 6*η*o at h₀
    linarith only [h₀,hu]
  have h₂ : (1-η)*m.W K H ≤ m.W K (H-b) := by
    by_cases hz : H = 0
    · rw [hz,Nat.zero_sub]
      exact mul_le_of_le_one_left (m.nn _ _) (by linarith)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (H:ℝ))
    have hd := m.deletion K (Nat.sub_le H b)
    rw [Nat.cast_sub hb] at hd
    change (b:ℝ) ≤ η*H at hl
    linarith only [hd,mul_le_mul_of_nonneg_right hl (m.nn K H)]
  have h₃ : (1-13*η)*o ≤ m.F false K (H-b) m.L := by
    have h₀ := (abs_le.mp ((m.compare hτ ha false K (Nat.sub_le H b)).trans ht)).1
    change -(6*η*o) ≤ m.F false K (H-b) m.L - m.W K (H-b) at h₀
    linarith only [h₀,h₂,mul_le_mul_of_nonneg_left h₁ hη,mul_nonneg (sq_nonneg η) ho]
  have h₄ : (1-14*η)*o ≤ weight n H b * m.F false K (H-b) m.L := by
    have hx := mul_le_mul hw h₃ (mul_nonneg (by linarith : 0 ≤ 1-13*η) ho)
      (weight_mem (card_le_univ m.L |>.trans_eq (Fintype.card_fin n))).1
    linarith only [hx,mul_nonneg (sq_nonneg η) ho]
  have hb' : b ≤ (univ : Finset (Fin n)).card :=
    hb.trans (card_le_card (subset_univ _))
  have hr := m.realized K hk b t hp univ [] (by simp) rfl hb'
  rw [funded,card_univ,Fintype.card_fin,← hK,inter_univ] at hr
  change weight n H b * m.F false K (H-b) m.L ≤
    reward m.I (m.rule K hk b t).policy + m.allowance b t univ at hr
  change m.allowance b t univ ≤ 5*η*o at hcost
  change (1-100*η)*o ≤ _
  linarith only [h₄,hr,hcost,mul_nonneg h.le ho]

end Market

open WidthBarrier Scan
variable {n r : ℕ} {ε : ℝ}

/-- The same table will be implemented once with flags and once with
counters. The designation is chosen from the instance. -/
theorem table (I : Instance n) {c : Fin n → Fin r}
    (hc : ∀ i j, c i = c j → (General.embed I).law i = (General.embed I).law j)
    (he : ε ∈ Set.Ioo (0:ℝ) 1) :
    ∃ (m : Market n) (K : Finset (Fin n)) (hk : K.card ≤ flagLimit r ε) (b : ℕ) (t : ℝ),
      m.I = I ∧ (1-ε)*online I ≤ reward I (m.rule K hk b t).policy := by
  let η := ε/100
  have hη : 0 < η := div_pos he.1 (by norm_num)
  have he' : η ≤ 1/100 := div_le_div_of_nonneg_right he.2.le (by norm_num)
  rcases (online_nonneg I).eq_or_lt with ho|ho
  · let m : Market n := ⟨I,univ,0,le_rfl⟩
    refine ⟨m,∅,by simp,0,0,rfl,?_⟩
    rw [← ho,mul_zero]
    exact nonneg_play _ _ _ _ _
  obtain ⟨j,hj,q,hq,hy,hs⟩ := select I hη he' ho hc
  let K := named I η q
  let m : Market n := ⟨I,univ \ K,q,hq.1⟩
  have hcap := gain_cap I hq.1 (A_ge hη he' j) hy
  have hk := named_budget (ε := ε) (η := η) rfl r hη he' hj (few I hη ho hcap hq.1)
  have ha (i) (hi : i ∈ m.L) : gain (m.I i) m.q ≤ η^5*online m.I := by
    exact le_of_not_gt fun hh ↦ (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ht := m.error hη he' (zero_lt_one.trans_le (A_ge hη he' _)) (log_bound hη he' hj) hcap
  obtain ⟨b,t,hw⟩ := m.payoff K hk rfl hη he' ha ht hq.2 hs
  rw [show 100*η = ε by unfold η; ring] at hw
  exact ⟨m,K,hk,b,t,rfl,hw⟩

end ProphetSeparation.Online

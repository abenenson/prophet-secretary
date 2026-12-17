module

public import ProphetSeparation.Online.Phase.Quota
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


variable {n e L : ℕ} {T τ : ℝ} {β : Type}
namespace Market
variable (m : Market n) {g : Fin n → β}

def bands (g : Fin n → β) (e L : ℕ) (T τ : ℝ) :=
  ∀ j < L, m.close g (m.floorAt e T j) 2 (τ*2^j/(L+1:ℝ))

def bill (e L : ℕ) (T : ℝ) (S : Finset (Fin n)) :=
  tiny L + 2*∑ j ∈ range L, m.slack e T j S

theorem bill_nn (S) : 0 ≤ m.bill e L T S :=
  add_nonneg (tiny_pos _).le (mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ m.slack_nn _))

theorem bill_mean (he : 0 < e) (hn : e ≤ n) (ht : (200:ℝ)*(L+1) ≤ T) :
    (𝔼 S ∈ slice (Fin n) e, m.bill e L T S) ≤ 2*tiny L := by
  have hh := slice_ne (show e ≤ Fintype.card (Fin n) by simpa)
  unfold bill
  rw [expect_add_distrib,expect_const hh,← mul_expect,expect_sum_comm]
  have h := sum_le_sum (s := range L) (fun j _ ↦ m.slack_mean he hn (by linarith) j)
  rw [sum_const,card_range,nsmul_eq_mul] at h
  linarith only [h,union_tiny ht]

private theorem band (he : 0 < e) (hn : e ≤ n) (ht : 4 ≤ T) (hτ : 0 ≤ τ)
    (hb : m.bands g e L T τ) {S : Finset (Fin n)} (hs : S.card = e)
    {i j : Fin n} (hi : i ∈ S) (hg : g i = g j) (b : ℕ) (hl : b < L) :
    (∑ r ∈ Ico (e/2^(b+1)) (e/2^b), 𝔼 R ∈ (S.erase i).powersetCard r, m.gap i j R) ≤
      (e:ℝ)*(τ/(L+1:ℝ)+2*m.slack e T b S) := by
  let z := m.floorAt e T b
  let u := τ*2^b/(L+1:ℝ)
  have hz : z ∈ Set.Icc (0:ℝ) 2 := m.price_mem _
  have h (R : Finset (Fin n)) : m.gap i j R ≤ u + z*m.miss z R := by
    apply max_le _ (add_nonneg (by unfold u; positivity) (mul_nonneg hz.1 (m.miss_mem z R).1))
    rcases le_total z (m.V R) with h|h
    · exact (hb b hl i j hg _ ⟨h,(m.val_mem R).2.trans (by norm_num)⟩).trans
        (le_add_of_nonneg_right (mul_nonneg hz.1 (m.miss_mem z R).1))
    have hg' : m.G i z - m.G j z ≤ u := hb b hl i j hg _ ⟨le_rfl,hz.2⟩
    have hm := m.mono i h
    unfold step at hm
    linarith only [hm,hg',m.anti j h,m.weak z R]
  have hu (r) (hr : r ∈ Ico (e/2^(b+1)) (e/2^b)) :
      (𝔼 R ∈ (S.erase i).powersetCard r, m.gap i j R) ≤ u + 2*m.slack e T b S := by
    have hr' := (mem_Ico.mp hr).2.trans_le (Nat.div_le_self _ _)
    have hv : r ≤ (S.erase i).card := by rw [card_erase_of_mem hi,hs];omega
    refine (expect_le_expect (fun R _ ↦ h R)).trans ?_
    rw [expect_add_distrib,expect_const (powersetCard_nonempty.mpr hv)]
    exact add_le_add le_rfl (m.follow he hn ht hs hi hr' (mem_Ico.mp hr).1)
  refine (sum_le_sum hu).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_add,mul_add (e:ℝ)]
  have hi' : (Ico (e/2^(b+1)) (e/2^b)).card ≤ e/2^b := by rw [Nat.card_Ico];exact Nat.sub_le ..
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hi'.trans (Nat.div_le_self _ _))) (mul_nonneg (by norm_num) (m.slack_nn _)))
  have hd : ((Ico (e/2^(b+1)) (e/2^b)).card:ℝ)*2^b ≤ e := by
    exact_mod_cast (Nat.le_div_iff_mul_le (by positivity : 0 < 2^b)).mp hi'
  unfold u
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hd
    (by positivity : 0 ≤ τ/(L+1:ℝ)))
  ring

theorem swap_limit (he : 0 < e) (hn : e ≤ n) (ht : 4 ≤ T) (hτ : 0 ≤ τ)
    (hb : m.bands g e L T τ) {S : Finset (Fin n)} (hs : S.card = e)
    {i j : Fin n} (hi : i ∈ S) (hj : j ∉ S) (hg : g i = g j) :
    m.V S - m.V (insert j (S.erase i)) ≤ τ + m.bill e L T S := by
  let f (r : ℕ) := 𝔼 R ∈ (S.erase i).powersetCard r, m.gap i j R
  let x (b : ℕ) := ∑ r ∈ range (e/2^b), f r
  have h (b) (hl : b ∈ range L) :
      x b - x (b+1) ≤ (e:ℝ)*(τ/(L+1:ℝ)+2*m.slack e T b S) := by
    have ha : e / 2^(b+1) ≤ e / 2^b := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact Nat.div_le_self _ _
    unfold x
    rw [← sum_range_add_sum_Ico f ha,add_sub_cancel_left]
    exact m.band he hn ht hτ hb hs hi hg b (mem_range.mp hl)
  have hu := sum_le_sum h
  rw [sum_range_sub',← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,← mul_sum] at hu
  have hl : x L ≤ e * tiny L := by
    have hu' : ∀ r ∈ range (e/2^L), f r ≤ 1 := by
      intro r hr
      have hv := (mem_range.mp hr).trans_le (Nat.div_le_self _ _)
      have hn' := powersetCard_nonempty.mpr (show r ≤ (S.erase i).card by
        rw [card_erase_of_mem hi,hs];omega)
      refine (expect_le_expect (s := (S.erase i).powersetCard r) (f := m.gap i j)
        (g := fun _ ↦ (1:ℝ)) ?_).trans_eq (expect_const hn' _)
      intro R _
      exact max_le ((sub_le_self _ (m.G_mem j (m.val_mem R).1).1).trans
        (m.G_mem i (m.val_mem R).1).2) zero_le_one
    refine (sum_le_sum hu').trans ?_
    rw [sum_const,card_range,nsmul_eq_mul,mul_one,tiny,← mul_div_assoc,mul_one,
      le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self e (2^L)
  have hd : L*(τ/(L+1:ℝ)) ≤ τ := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have hx := m.interchange (S.erase i) i j (notMem_erase _ _)
    (fun h ↦ hj (mem_of_mem_erase h))
  rw [insert_erase hi,insertMean,card_erase_add_one hi,← Nat.cast_succ,Nat.succ_eq_add_one,
    card_erase_add_one hi,hs] at hx
  refine hx.trans ((div_le_iff₀ (by positivity : (0:ℝ)<e)).mpr ?_)
  have heq : ∑ r ∈ range e, f r = x 0 := by simp [x]
  rw [bill]
  change (∑ r ∈ range e, f r) ≤ _
  rw [heq]
  linarith only [hu,hl,mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) e)]


def boundary (e L : ℕ) (T τ : ℝ) (S : Finset (Fin n)) :=
  τ * (∑ i ∈ S, m.charge (e/2^L) S i) + (tiny L + m.bill e L T S)

theorem boundary_mean (he : 0 < e) (hn : e ≤ n) (ht : (200:ℝ)*(L+1) ≤ T) :
    (𝔼 S ∈ slice (Fin n) e, m.boundary e L T τ S) ≤
      τ*(m.avg e - m.avg (e/2^L)) + 3*tiny L := by
  unfold boundary
  rw [expect_add_distrib,← mul_expect,m.charges he hn (Nat.div_le_self ..),
    expect_add_distrib,expect_const (slice_ne (by simpa : e ≤ Fintype.card (Fin n)))]
  linarith only [m.bill_mean he hn ht]

private theorem charge_sq {x d c ξ y : ℝ} (hx : 0 ≤ x) (hτ : 0 ≤ τ)
    (hy : 0 ≤ y) (hc : 0 ≤ c) (hξ : 0 ≤ ξ)
    (hd : x ≤ d) (ha : d ≤ c + ξ) (hb : x ≤ τ + y) :
    x^2 ≤ τ*c + (ξ+y)*d := by
  have hn := hx.trans hd
  rcases le_total x τ with h|h
  · linarith only [mul_le_mul_of_nonneg_left (hd.trans ha) hx,
      mul_le_mul_of_nonneg_right h hc,mul_le_mul_of_nonneg_right hd hξ,mul_nonneg hy hn]
  · linarith only [mul_le_mul_of_nonneg_left hb hx,mul_le_mul_of_nonneg_left (hd.trans ha) hτ,
      mul_le_mul_of_nonneg_right (h.trans hd) hξ,mul_le_mul_of_nonneg_right hd hy]

theorem boundary_variance [Fintype β] [DecidableEq β]
    (he : 0 < e) (hn : e ≤ n) (ht : 4 ≤ T) (hτ : 0 ≤ τ)
    (hb : m.bands g e L T τ) (P : Finset (Fin n)) (hp : P ∈ slice (Fin n) e) :
    varOn (Group.fiber g P) m.V ≤ Group.project g (m.boundary e L T τ) P := by
  let c := e/2^L
  let A (S : Finset (Fin n)) (i) := τ * m.charge c S i +
    (tiny L + m.bill e L T S)*m.drop S i
  have ha (S i) : 0 ≤ A S i := add_nonneg (mul_nonneg hτ (m.charge_nn ..))
    (mul_nonneg (add_nonneg (tiny_pos _).le (m.bill_nn _)) (m.drop_nn ..))
  have hd (S : Finset (Fin n)) (hs : S.card = e) (i) (hi : i ∈ S) (j) (hj : j ∉ S)
      (hg : g i = g j) (hl : m.V (insert j (S.erase i)) ≤ m.V S) :
      (m.V S - m.V (insert j (S.erase i)))^2 ≤ A S i := by
    refine charge_sq (sub_nonneg.mpr hl) hτ (m.bill_nn _) (m.charge_nn ..) (tiny_pos _).le
      (sub_le_sub_left (m.V_le (subset_insert ..)) _) ?_ (m.swap_limit he hn ht hτ hb hs hi hj hg)
    refine (m.drop_bound (c := c) (by rw [hs];exact Nat.div_le_self ..) hi).trans
      (add_le_add le_rfl ?_)
    rw [hs,tiny,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast Nat.div_mul_le_self e (2^L)
  refine (Group.variance g P m.V A (fun _ _ _ _ ↦ ha ..) ?_).trans ?_
  · intro S hs i hi j hj hg U
    have hS := (Group.card_eq (Group.mem_fiber.mp hs)).trans (mem_slice.mp hp)
    rcases le_total (m.V U) (m.V S) with h|h
    · exact (hd S hS i hi j hj hg h).trans (le_add_of_nonneg_right (ha ..))
    have hu : U.erase j = S.erase i := erase_insert (fun h ↦ hj (mem_of_mem_erase h))
    have heq : insert i (U.erase j) = S := by rw [hu,insert_erase hi]
    have hu' : U.card = e := by
      unfold U
      rw [card_insert_of_notMem (show j ∉ S.erase i from fun h ↦ hj (mem_of_mem_erase h)),
        card_erase_add_one hi,hS]
    have hw := hd U hu' j (mem_insert_self ..) i (by simp [U,show i ≠ j by rintro rfl;contradiction])
      hg.symm (by rw [heq];exact h)
    rw [heq,sub_sq_comm] at hw
    exact hw.trans (le_add_of_nonneg_left (ha ..))
  · apply expect_le_expect
    intro S _
    simp only [A,sum_add_distrib,← mul_sum,boundary,c]
    exact add_le_add le_rfl (mul_le_of_le_one_right (add_nonneg (tiny_pos _).le (m.bill_nn _))
      ((m.drops S).trans (m.val_mem _).2))

end Market

end Phase

end ProphetSeparation.Online

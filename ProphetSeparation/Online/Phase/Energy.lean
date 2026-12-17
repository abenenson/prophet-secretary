module

public import ProphetSeparation.Online.Phase.Fiber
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


variable {α : Type} [DecidableEq α] [Fintype α] {t : ℕ}

def down (d : Finset α → α → ℝ) (S : Finset α) := 𝔼 i ∈ S, d S i
def liftChild (Y : Finset α → ℝ) (S : Finset α) (i : α) := Y (S.erase i)

omit [Fintype α] in
theorem shrink {P : Finset α} (ht : t < P.card) (Y : Finset α → ℝ) :
    (𝔼 S ∈ P.powersetCard (t+1), down (liftChild Y) S) = 𝔼 S ∈ P.powersetCard t, Y S := by
  unfold down
  rw [← outside_sample ht Y, ← marked P t (liftChild Y)]
  refine expect_congr rfl fun i hi ↦ expect_congr rfl fun S hS ↦ ?_
  rw [liftChild,erase_insert (show i ∉ S from
    fun h ↦ notMem_erase _ _ ((mem_powersetCard.mp hS).1 h))]

theorem shrink_all (ht : t < Fintype.card α) (Y : Finset α → ℝ) :
    (𝔼 S ∈ slice α (t+1), down (liftChild Y) S) = 𝔼 S ∈ slice α t, Y S :=
  shrink (by simpa) Y

omit [DecidableEq α] [Fintype α] in
theorem var_nn (s : Finset α) (Y : α → ℝ) : 0 ≤ varOn s Y :=
  expect_nonneg fun _ _ ↦ sq_nonneg _

omit [DecidableEq α] [Fintype α] in
theorem perturb {s : Finset α} (hs : s.Nonempty) {Y r : α → ℝ} (u : ℝ)
    (hr : (𝔼 S ∈ s, r S) = 0) :
    u*((𝔼 S ∈ s, (Y S + r S)^2) - (𝔼 S ∈ s, Y S^2) -
      (u+1)*(𝔼 S ∈ s, r S^2)) ≤ varOn s Y := by
  rw [variance_eq _ hs]
  have he := expect_nonneg (s := s) (fun i _ ↦
    sq_nonneg (Y i - (𝔼 S ∈ s, Y S) - u*r i))
  have e (i) : 2*Y i*(u*r i) = u*(2*Y i*r i) := by ring
  simp only [e,sub_sq,add_sq,sub_mul, mul_sub, expect_add_distrib, expect_sub_distrib,
    ← mul_expect,← expect_mul,expect_const hs,hr,mul_pow] at he ⊢
  linarith


/-- For each edge, d is the change in an increasing 1-Lipschitz
Bellman update when its child moves by Y. -/
theorem dissipation {Y : Finset α → ℝ} {d : Finset α → α → ℝ}
    (ht : t < Fintype.card α)
    (hd : ∀ S ∈ slice α (t+1), ∀ i ∈ S, (d S i)^2 ≤ d S i * Y (S.erase i)) :
    varOn (slice α (t+1)) (down d) ≤
      4*((t:ℝ)+1)*((𝔼 R ∈ slice α t, Y R^2) - (𝔼 S ∈ slice α (t+1), down d S^2)) := by
  have hv := variance_delete (P := univ) (k := t+1) (f := down d) (by simpa) Y
  have aux (S) (hs : S ∈ slice α (t+1)) :
      (𝔼 i ∈ S, (down d S - Y (S.erase i))^2) ≤
        2*(down (liftChild (fun R ↦ Y R^2)) S - down d S^2) := by
    have hn : S.Nonempty := card_pos.mp (by rw [mem_slice.mp hs];omega)
    have h := expect_le_expect (s := S) (g := fun i ↦
      2*Y (S.erase i)^2 - 4*down d S*d S i + 2*(down d S)^2)
      (f := fun i ↦ (down d S - Y (S.erase i))^2)
      (fun i hi ↦ by linarith only [hd S hs i hi, sq_nonneg (down d S + Y (S.erase i) - 2*d S i)])
    simp only [expect_add_distrib,expect_sub_distrib,← mul_expect,expect_const hn] at h
    unfold down at h ⊢
    unfold liftChild
    linarith only [h]
  have h := expect_le_expect aux
  rw [← mul_expect,expect_sub_distrib,shrink_all ht] at h
  rw [Nat.cast_add,Nat.cast_one] at hv
  exact hv.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring))

theorem energy {Y r : Finset α → ℝ} {d : Finset α → α → ℝ}
    (ht : t < Fintype.card α)
    (hd : ∀ S ∈ slice α (t+1), ∀ i ∈ S, (d S i)^2 ≤ d S i * Y (S.erase i))
    (hr : (𝔼 S ∈ slice α (t+1), r S) = 0) :
    (𝔼 S ∈ slice α (t+1), (down d S + r S)^2) ≤
      (𝔼 R ∈ slice α t, Y R^2) + (8*((t:ℝ)+1)+1)*(𝔼 S ∈ slice α (t+1), r S^2)
        - ((𝔼 R ∈ slice α t, Y R^2) - (𝔼 S ∈ slice α (t+1), down d S^2))/2 := by
  have h := (perturb (Y := down d) (slice_ne ht) (8*((t:ℝ)+1)) hr).trans (dissipation ht hd)
  apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ)+1 by positivity)
  linarith only [h]



def cost (t : ℕ) (c : ℝ) (Y : Finset α → ℝ) :=
  (𝔼 S ∈ slice α t, Y S^2) + c * varOn (slice α t) Y

/-- A backward estimate for the execution loss. The extra variance weight
increases during a phase, paying for a centered jump at its next reset.
Taking a positive part cannot decrease the mean of the propagated shortfall. -/
theorem backwards (ht : t < Fintype.card α) {X Y r : Finset α → ℝ}
    (hn : ∀ S ∈ slice α t, 0 ≤ Y S) (hr : (𝔼 S ∈ slice α (t+1), r S) = 0)
    (he : ∀ S ∈ slice α (t+1), X S = max (down (liftChild Y) S + r S) 0)
    {c c' : ℝ} (hc : c' ∈ Set.Icc (0:ℝ) 1)
    (hd : (c'-c)*(8*((t:ℝ)+1)+2) ≤ 1) :
    cost (t+1) c' X ≤ cost t c Y +
      2*(8*((t:ℝ)+1)+1)*(𝔼 S ∈ slice α (t+1), r S^2) := by
  have hm : (𝔼 S ∈ slice α t, Y S)^2 ≤ (𝔼 S ∈ slice α (t+1), X S)^2 := by
    apply pow_le_pow_left₀ (expect_nonneg hn) _ 2
    have h := expect_le_expect (s := slice α (t+1)) (f := fun S ↦ down (liftChild Y) S + r S)
      (g := X) (fun S hs ↦ (le_max_left _ _).trans_eq (he S hs).symm)
    rwa [expect_add_distrib,hr,add_zero,shrink_all ht] at h
  let v := varOn (slice α t) Y
  let w := varOn (slice α (t+1)) (down (liftChild Y))
  let D := (𝔼 S ∈ slice α t, Y S^2) - (𝔼 S ∈ slice α (t+1), down (liftChild Y) S^2)
  have hD : v - w = D := by
    unfold v w D
    rw [variance_eq _ (slice_ne ht.le),variance_eq _ (slice_ne ht),shrink_all ht]
    ring
  have hY : ∀ S ∈ slice α (t+1), ∀ i ∈ S, (liftChild Y S i)^2 ≤
      liftChild Y S i * Y (S.erase i) := by intros; rw [liftChild,sq]
  have hw : w ≤ 4*((t:ℝ)+1)*D := dissipation ht hY
  have h0 : 0 ≤ D := nonneg_of_mul_nonneg_right ((var_nn _ _).trans hw) (by positivity)
  have h1 : (c'-c)*v ≤ D/2 := by
    rcases le_total c' c with h|h
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (var_nn _ _))
        (by positivity)
    · have hu : v ≤ (4*((t:ℝ)+1)+1)*D := by linarith only [hw,hD]
      linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h),
        mul_le_mul_of_nonneg_right hd h0]
  let R := (8*((t:ℝ)+1)+1)*(𝔼 S ∈ slice α (t+1), r S^2)
  have hR : 0 ≤ R := mul_nonneg (by positivity) (expect_nonneg fun _ _ ↦ sq_nonneg _)
  have hX : (𝔼 S ∈ slice α (t+1), X S^2) ≤ (𝔼 S ∈ slice α t, Y S^2) + R - D/2 := by
    refine le_trans (expect_le_expect ?_) (energy ht hY hr)
    intro S hs
    rw [he _ hs]
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hV : varOn (slice α (t+1)) X ≤ v + R := by
    unfold v
    rw [variance_eq _ (slice_ne ht),variance_eq _ (slice_ne ht.le)]
    linarith only [hm,hX,h0]
  unfold cost
  change _ + c' * _ ≤ _ + c * v + _
  have h2 := (mul_le_mul_of_nonneg_left hV hc.1)
  have h3 := mul_le_of_le_one_left hR hc.2
  unfold R at *
  linarith only [h1,hX,h2,h3]


end Phase

end ProphetSeparation.Online

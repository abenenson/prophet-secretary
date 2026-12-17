module

public import ProphetSeparation.Online.Phase.Profile
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace ProphetSeparation.Online
open Finset

namespace Phase


namespace Profile

variable {α : Type} [DecidableEq α] [Fintype α] {L G : ℕ}
variable (g : α → Name L G) (K : Fin (2*L) → ℕ)

def fits (S : Finset α) := ∀ d, (S ∩ bucket g d).card ≤ K d

def width (v : ℕ) (d : Fin (2*L)) : ℕ :=
  v + (2*K d*Nat.clog 2 (((bucket g d).image g).card+3)+1)

omit [DecidableEq α] [Fintype α] in
private theorem rest {S T : Finset α} (hc : S.card = T.card)
    (he : ∀ b, b ≠ none → Sparse.counts g S b = Sparse.counts g T b) :
    Sparse.counts g S = Sparse.counts g T := by
  have h (U : Finset α) : ∑ b, Sparse.counts g U b = U.card := by
    simp only [Sparse.counts]
    exact card_eq_sum_card_fiberwise (f := g) (fun _ _ ↦ mem_univ _) |>.symm
  have h0 := (h S).trans (hc.trans (h T).symm)
  rw [← add_sum_erase _ _ (mem_univ none), ← add_sum_erase univ (Sparse.counts g T)
    (mem_univ none),sum_congr rfl (show ∀ b ∈ univ.erase none, Sparse.counts g S b =
      Sparse.counts g T b from fun b hb ↦ he b (mem_erase.mp hb).1)] at h0
  funext b
  by_cases hb : b = none
  · subst b; exact Nat.add_right_cancel h0
  exact he b hb

theorem store (v : ℕ) (hv : ∀ d, (bucket g d).card+1 ≤ 2^v) :
    ∃ R : Record α (∑ d, width g K v d), ∀ {S T : Finset α}, S.card = T.card → R.key S = R.key T →
      (fits g K S ↔ fits g K T) ∧ (fits g K S → Sparse.counts g S = Sparse.counts g T) := by
  choose r hr using fun d ↦ Record.bucket (bucket g d) g (K d) v (hv d)
  obtain ⟨R,hR⟩ := Record.join (b := width g K v) r le_rfl
  refine ⟨R,?_⟩
  intro S T hc he
  have hh (d) := hr d (hR he d)
  refine ⟨forall_congr' (fun d ↦ by rw [(hh d).1]),fun hf ↦ rest g hc ?_⟩
  rintro (_|⟨d,u⟩) hb
  · contradiction
  have hu (U : Finset α) :
      Sparse.counts g (U ∩ bucket g d) (some ⟨d,u⟩) = Sparse.counts g U (some ⟨d,u⟩) := by
    unfold Sparse.counts
    congr 1
    ext i
    simp only [mem_filter,mem_inter,bucket,mem_univ,true_and]
    grind
  simpa only [hu] using congrFun ((hh d).2 (hf d)) (some ⟨d,u⟩)

omit [DecidableEq α] in
theorem width_le {v T : ℕ} {d : Fin (2*L)} {μ : ℝ} (hμ : 0 ≤ μ)
    (hk : (K d : ℝ) ≤ 4*μ + 2*T + 1) (hv : (bucket g d).card + 3 ≤ 2^v) :
    (width g K v d : ℝ) ≤ v + (2*(2*(T:ℝ)+1)*v+1) +
      8*((2+2*(L:ℝ)*Nat.clog 2 G)* (μ*2^d.val)) := by
  have h := names g d
  have h' := Nat.clog_le_of_le_pow ((Nat.add_le_add_right (card_image_le (f := g) (s := bucket g d)) 3).trans hv)
  let x := Nat.clog 2 (((bucket g d).image g).card+3)
  have hu : (x:ℝ) ≤ (2+2*(L:ℝ)*Nat.clog 2 G)*2^d.val := by exact_mod_cast h
  have hq : (x:ℝ) ≤ v := by exact_mod_cast h'
  unfold width
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) x),
    mul_le_mul_of_nonneg_left hu hμ,mul_le_mul_of_nonneg_left hq (show (0:ℝ) ≤ 2*T+1 by positivity)]


variable {ι : Type} [Fintype ι] {η : ℝ}
variable (p : ι → α → Name (depth η) (alphabet η))
variable (cap : ι → Fin (2*depth η) → ℕ)

omit [DecidableEq α] in
theorem width_budget (hc : Fintype.card ι ≤ phaseLimit η)
    (hv : ∀ j d, (bucket (p j) d).card+3 ≤ 2^nameBits η)
    (μ : ι → Fin (2*depth η) → ℝ) (hμ : ∀ j d, 0 ≤ μ j d)
    (hk : ∀ j d, (cap j d:ℝ) ≤ 4*μ j d + 2*tests η + 1)
    (ht : ∑ j, ∑ d, μ j d * 2^d.val ≤ massLimit η) :
    ∑ j, ∑ d, width (p j) (cap j) (nameBits η) d ≤ recordBits η := by
  let v := nameBits η
  let m : ℕ := v + (2*(2*tests η+1)*v+1)
  have h : (∑ j, ∑ d, width (p j) (cap j) v d : ℕ) ≤
      Fintype.card ι*(2*depth η)*m + 8*unitBits η*massLimit η := by
    have hi : ∀ j d, (width (p j) (cap j) v d:ℝ) ≤
        m + (8*(unitBits η:ℝ))*(μ j d*2^d.val) := by
      intro j d
      simpa only [m,v,unitBits,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
        using width_le (p j) (cap j) (hμ j d) (hk j d) (hv j d)
    have h' := sum_le_sum (s := univ) fun j _ ↦ sum_le_sum (s := univ) fun d _ ↦ hi j d
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_sum] at h'
    have hm := mul_le_mul_of_nonneg_left ht (show 0 ≤ 8*(unitBits η:ℝ) by positivity)
    have hj := h'.trans (add_le_add le_rfl hm)
    simp only [← Nat.cast_sum,← mul_assoc] at hj
    exact_mod_cast hj
  have hu : 1 ≤ digitBits η := Nat.clog_pos (by decide) (by omega)
  refine h.trans ?_
  have ha := Nat.mul_le_mul_right m (Nat.mul_le_mul_right (2*depth η) hc)
  refine (Nat.add_le_add_right ha _).trans ?_
  unfold recordBits slots
  refine le_trans ?_ (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hu) _)
  unfold m v
  exact le_of_eq (by ring)

/-- All phase records run from the beginning. Before decoding the profile
at a given rank, its exact bucket counts decide whether overflow occurred. -/
theorem memory (hc : Fintype.card ι ≤ phaseLimit η)
    (hv : ∀ j d, (bucket (p j) d).card+3 ≤ 2^nameBits η)
    (μ : ι → Fin (2*depth η) → ℝ) (hμ : ∀ j d, 0 ≤ μ j d)
    (hk : ∀ j d, (cap j d:ℝ) ≤ 4*μ j d + 2*tests η + 1)
    (ht : ∑ j, ∑ d, μ j d * 2^d.val ≤ massLimit η) :
    ∃ R : Record α (recordBits η), ∀ {S T : Finset α}, S.card = T.card → R.key S = R.key T →
      ∀ j, (fits (p j) (cap j) S ↔ fits (p j) (cap j) T) ∧
        (fits (p j) (cap j) S → Sparse.counts (p j) S = Sparse.counts (p j) T) := by
  choose r hr using fun j ↦ store (p j) (cap j) (nameBits η)
    (fun d ↦ le_trans (by omega) (hv j d))
  obtain ⟨R,hR⟩ := Record.join r (width_budget p cap hc hv μ hμ hk ht)
  exact ⟨R,fun hs he j ↦ hr j hs (hR he j)⟩

end Profile

end Phase

end ProphetSeparation.Online

module

public import ProphetSeparation.Barrier.Order
public import ProphetSeparation.Upper.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Payment bounds for first-eligible rules

Rejecting zero is without loss. Since all other competitors pay at least the
sure price, their expected surplus above that price is nonnegative even if
eligibility differs from one identity to the next.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Barrier

open Finset Upper

variable {N : ℕ} {K : ℝ}

/-- Per-identity estimates needed in the finite game. -/
structure Light (L : Law) (a h : ℝ) (G : ℝ → ℝ → ℝ) : Prop where
  small : L.mean id ≤ 2*h
  rare : ∀ f : Rule, f 0 = false → 1 - pass L f ≤ h
  surplus : ∀ f : Rule, f 0 = false → a * (1 - pass L f) ≤ act L f 0
  step : ∀ w y, 0 ≤ w → 0 ≤ y → Upper.step L w y ≤ y + h * G w y

theorem light (D : Profile) (hN : 0 < N) (hK : 2 ≤ K) :
    Light (D.competitor hN hK) D.a (1 / N) (gain D.p D.vs) := by
  let L := D.competitor hN hK
  have hk : 0 < K := by linarith
  constructor
  · have h : L.mean id ≤ step L 1 0 := by
      refine sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left ?_ (L.mass_nonneg v hv)
      simp
    have g := D.gain_le (δ := 1) (ε := 0) zero_le_one le_rfl
      (show (1 : ℝ) ≤ 0 + 1 by norm_num) (show (0 : ℝ) ≤ 0 + 0 by norm_num)
    have g' : gain D.p D.vs 1 0 ≤ 2 := by
      simpa [gain, total_const] using g
    refine (h.trans (D.step_bound hN hK zero_le_one le_rfl)).trans ?_
    rw [zero_add, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right g' (Nat.cast_nonneg _)
  · intro f hf
    let r := fun v ↦ (if f v then (0 : ℝ) else 1) - 1
    have h : total (fun _ ↦ (-1 : ℝ)) D.vs ≤ total r D.vs + D.vs.length * 0 := by
      apply total_bound
      intro v _
      unfold r
      split <;> norm_num
    rw [total_const, mul_zero, add_zero] at h
    have hr : -1 ≤ r K := by unfold r; split <;> norm_num
    have hi : -1 ≤ 1 / K * r K + D.p * total r D.vs := by
      linarith only [mul_le_mul_of_nonneg_left h D.rate,
        mul_le_mul_of_nonneg_left hr (show 0 ≤ 1 / K by positivity),
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hK, D.sparse]
    unfold pass
    rw [D.mean_eq]
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    change 1 - (1 + (1 / K * r K + D.p * total r D.vs) / N) ≤ _
    have hdiv := div_le_div_of_nonneg_right hi (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    rw [neg_div] at hdiv
    linarith only [hdiv]
  · intro f hf
    have h : D.a ≤ act L f D.a := by
      have e : D.a = ∑ v ∈ L.support, L.mass v * D.a := by rw [← sum_mul, L.total, one_mul]
      refine e.trans_le (sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left ?_
        (L.mass_nonneg v hv))
      dsimp only
      split
      · next h =>
        change v ∈ insert 0 (insert K D.vs.toFinset) at hv
        simp only [mem_insert, List.mem_toFinset] at hv
        rcases hv with rfl | rfl | hv
        · simp [hf] at h
        · have hx := D.ordered
          have hb : D.a ≤ 3 / 2 := by
            cases e : D.vs with
            | nil => rw [e] at hx; exact hx
            | cons v vs =>
              have he := hx.mem (x := v) (by simp [e])
              exact he.1.trans he.2
          linarith
        · exact (D.ordered.mem hv).1
      · exact le_rfl
    rw [act_affine] at h
    change D.a * (1 - pass L f) ≤ act L f 0
    linarith
  · intro w y hw hy
    simpa only [one_div, inv_mul_eq_div] using D.step_bound hN hK hw hy

theorem scaled_act_le (L : Law) (f : Rule) (w y : ℝ) :
    w * act L f 0 + pass L f * y ≤ step L w y := by
  unfold act pass Law.mean step
  rw [mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun v hv ↦ ?_
  by_cases h : f v
  · simp only [h, ↓reduceIte, mul_zero, zero_mul, add_zero]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (L.mass_nonneg v hv)
  · simp only [h, Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, zero_add]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (L.mass_nonneg v hv)

/-- The sure-price surplus is increasing in the fraction of slots still live. -/
theorem Light.response {L : Law} {a h : ℝ} {G : ℝ → ℝ → ℝ} (hl : Light L a h G)
    {f : Rule} (hf : f 0 = false) {w W y : ℝ}
    (hw : w ≤ W) (hW : 0 ≤ W) (hy : 0 ≤ y) :
    w * (act L f 0 - a * (1 - pass L f)) + pass L f * (y - a * W) ≤
      y - a * W + h * G W y := by
  have he := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (hl.surplus f hf))
  have hi := (scaled_act_le L f W y).trans (hl.step W y hW hy)
  linarith only [he, hi]

/-- One competitor step after combining the pending and the already-rejected
sure-offer states. The error includes a random deletion and a possible lost trigger. -/
theorem Light.combine {L : Law} {a h : ℝ} {G : ℝ → ℝ → ℝ} (hl : Light L a h G)
    {f : Rule} (hf : f 0 = false) {j m d V B W y E : ℝ}
    (hh : 0 ≤ h) (hd : d ∈ Set.Icc (0 : ℝ) 1) (hB : B ∈ Set.Icc (0 : ℝ) 2)
    (hW : 0 ≤ W) (hy : 0 ≤ y) (hE : 0 ≤ E)
    (hw : h * (j + m - d) ≤ W)
    (ih : h * (j * V + (m + 1 - d) * B) ≤
      h * (j + m - d) * a + (y - a * W) + E) :
    h * (d * a + (1-d) * (B + 2*h) + j * act L f V + m * act L f B) ≤
      h * (j + m) * a + (y - a * W) + h * G W y + E + 4*h*h := by
  have hp := pass_mem L f
  have h₁ := hl.response hf hw hW hy
  have h₂ := mul_le_mul_of_nonneg_left ih hp.1
  have h₃ := mul_le_of_le_one_left hE hp.2
  have he : d * act L f 0 + (1-d) * ((1 - pass L f) * B + 2*h) ≤ 4*h := by
    have hb := mul_le_mul (hl.rare f hf) hB.2 hB.1 hh
    have hx : act L f 0 ≤ 4*h := (act_bounds _ _).2.trans (hl.small.trans (by linarith))
    have ha := mul_le_mul_of_nonneg_left hx hd.1
    have hc := mul_le_mul_of_nonneg_left (show (1-pass L f)*B + 2*h ≤ 4*h by linarith)
      (sub_nonneg.mpr hd.2)
    linarith
  rw [act_affine L f V, act_affine L f B]
  linarith only [h₁, h₂, h₃, mul_le_mul_of_nonneg_left he hh]

end ProphetSeparation.Barrier

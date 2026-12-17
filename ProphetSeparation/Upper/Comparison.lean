module

public import ProphetSeparation.Upper.Witness
public import ProphetSeparation.Upper.Poisson
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite comparison by telescoping

A common pair of upper functions bounds the finite and Poisson recursions.
The finite mesh can be much finer than the mesh specifying these functions.
Across one finite step, monotonicity bounds the loss by the increments of
the two upper functions. The increments telescope over the entire horizon.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Upper

open Set MeasureTheory


theorem total_bound {f g : ℝ → ℝ} {vs : List ℝ} {c : ℝ}
    (h : ∀ v ∈ vs, f v ≤ g v + c) :
    total f vs ≤ total g vs + vs.length * c := by
  induction vs with
  | nil => simp [total]
  | cons v vs ih =>
    simp only [total, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [h v List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]

namespace Profile

variable (D : Profile)

/-- One-sided continuity estimate, valid even across a price crossing. -/
theorem gain_le {w y w' y' δ ε : ℝ} (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (hw : w ≤ w' + δ) (hy : y' ≤ y + ε) :
    gain D.p D.vs w y ≤ gain D.p D.vs w' y' + 2 * δ + ε := by
  have h (v : ℝ) (hv : v ∈ D.vs) :
      max (w * v - y) 0 ≤ max (w' * v - y') 0 + (δ * (3 / 2) + ε) := by
    obtain ⟨hl, hu⟩ := D.ordered.mem hv
    refine max_le ?_ (by linarith [le_max_right (w' * v - y') 0])
    linarith [le_max_left (w' * v - y') 0,
      mul_le_mul_of_nonneg_left hu hd,
      mul_le_mul_of_nonneg_right hw (D.base.trans hl)]
  unfold gain
  linarith only [hw, hd, he, mul_le_mul_of_nonneg_left (total_bound h) D.rate,
    mul_le_mul_of_nonneg_right D.sparse (show 0 ≤ δ * (3 / 2) + ε by positivity)]

theorem gain_nonneg {w : ℝ} (y : ℝ) (hw : 0 ≤ w) : 0 ≤ gain D.p D.vs w y :=
  add_nonneg hw (mul_nonneg D.rate (total_nonneg fun _ _ ↦ le_max_right _ _))

theorem step_le {N : ℕ} {K : ℝ} (hN : 0 < N) (hK : 2 ≤ K) {w x y : ℝ}
    (hw : 0 ≤ w) (h : x ≤ y) (hy : 0 ≤ y) :
    step (D.competitor hN hK) w x ≤ y + (1 / N) * gain D.p D.vs w y := by
  rw [one_div, inv_mul_eq_div]
  refine le_trans ?_ (D.step_bound hN hK hw hy)
  exact Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (max_le_max le_rfl h)
    ((D.competitor hN hK).mass_nonneg v hv)

end Profile

/-- A continuous pair of upper functions for the stream and pending states,
with right derivatives in the interior. They may be piecewise polynomial. -/
structure Envelope (D : Profile) where
  A : ℝ → ℝ
  Y : ℝ → ℝ
  dA : ℝ → ℝ
  dY : ℝ → ℝ
  ca : ContinuousOn A (Icc 0 1)
  cy : ContinuousOn Y (Icc 0 1)
  a0 : 0 ≤ A 0
  y0 : 0 ≤ Y 0
  da : ∀ t ∈ Ioo 0 1, HasDerivWithinAt A (dA t) (Ioi t) t
  dy : ∀ t ∈ Ioo 0 1, HasDerivWithinAt Y (dY t) (Ioi t) t
  ga : ∀ t ∈ Ioo 0 1, gain D.p D.vs 1 (A t) ≤ dA t
  gy : ∀ t ∈ Ioo 0 1, gain D.p D.vs t (Y t) + max D.a (A t) ≤ dY t

namespace Envelope

variable {D : Profile} (E : Envelope D)

private theorem increment {f d : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ x ∈ Ioo 0 1, HasDerivWithinAt f (d x) (Ioi x) x)
    {s t m : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s ≤ t)
    (hm : ∀ x ∈ Ioo s t, m ≤ d x) : (t - s) * m ≤ f t - f s := by
  have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hst
    (hc.mono (Icc_subset_Icc hs ht)) (fun x hx ↦ hd x (Ioo_subset_Ioo hs ht hx))
    (integrableOn_const (C := m) measure_Icc_lt_top.ne) hm
  simpa using h

theorem monoA : MonotoneOn E.A (Icc 0 1) := by
  intro s hs t ht h
  have e := increment E.ca E.da hs.1 ht.2 h fun x hx ↦
    (D.gain_nonneg _ zero_le_one).trans (E.ga x (Ioo_subset_Ioo hs.1 ht.2 hx))
  simpa using e

theorem monoY : MonotoneOn E.Y (Icc 0 1) := by
  intro s hs t ht h
  have e := increment E.cy E.dy hs.1 ht.2 h fun x hx ↦
    (add_nonneg (D.gain_nonneg _ (hs.1.trans hx.1.le))
      (D.base.trans (le_max_left _ _))).trans (E.gy x (Ioo_subset_Ioo hs.1 ht.2 hx))
  simpa using e

theorem nonnegA (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ E.A t :=
  E.a0.trans (E.monoA (left_mem_Icc.mpr zero_le_one) ht ht.1)

theorem nonnegY (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ E.Y t :=
  E.y0.trans (E.monoY (left_mem_Icc.mpr zero_le_one) ht ht.1)

private theorem jumpA {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s ≤ t) :
    (t - s) * (gain D.p D.vs 1 (E.A s) - (E.A t - E.A s)) ≤ E.A t - E.A s := by
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs, hst.trans ht⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hs.trans hst, ht⟩
  refine increment E.ca E.da hs ht hst fun x hx ↦ ?_
  have hx' := Ioo_subset_Ioo hs ht hx
  have h := D.gain_le (δ := 0) le_rfl (sub_nonneg.mpr (E.monoA hs' ht' hst))
    (show (1 : ℝ) ≤ 1 + 0 by simp)
    (show E.A x ≤ E.A s + (E.A t - E.A s) by
      linarith [E.monoA (Ioo_subset_Icc_self hx') ht' hx.2.le])
  linarith only [h, E.ga x hx']

private theorem jumpY {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s ≤ t) :
    (t - s) * (gain D.p D.vs t (E.Y s) + max D.a (E.A s) -
      (2 * (t - s) + (E.Y t - E.Y s))) ≤ E.Y t - E.Y s := by
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs, hst.trans ht⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hs.trans hst, ht⟩
  refine increment E.cy E.dy hs ht hst fun x hx ↦ ?_
  have hx' := Ioo_subset_Ioo hs ht hx
  have h := D.gain_le (sub_nonneg.mpr hst) (sub_nonneg.mpr (E.monoY hs' ht' hst))
    (show t ≤ x + (t - s) by linarith [hx.1])
    (show E.Y x ≤ E.Y s + (E.Y t - E.Y s) by
      linarith [E.monoY (Ioo_subset_Icc_self hx') ht' hx.2.le])
  have hm : max D.a (E.A s) ≤ max D.a (E.A x) :=
    max_le_max le_rfl (E.monoA hs' (Ioo_subset_Icc_self hx') hx.1.le)
  linarith only [h, E.gy x hx', hm]

variable {N : ℕ} {K : ℝ} (hN : 0 < N) (hK : 2 ≤ K)

private theorem upperStep {s t x u e : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (he : 0 ≤ e)
    (hx : x ≤ u + e) (h : 1 / (N : ℝ) = t) :
    step (D.competitor hN hK) s x ≤ u + e + t * gain D.p D.vs s u := by
  refine (D.step_le hN hK hs hx (add_nonneg hu he)).trans ?_
  rw [← h]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa using D.gain_le (δ := 0) (ε := 0) le_rfl le_rfl
    (show s ≤ s + 0 by simp) (show u ≤ u + e + 0 by linarith)

private theorem stepA {s h x : ℝ} (hs : 0 ≤ s) (ht : s + h ≤ 1)
    (hn : 0 ≤ h) (he : 1 / (N : ℝ) = h) (hx : x ≤ E.A s + h * E.A s) :
    step (D.competitor hN hK) 1 x ≤ E.A (s + h) + h * E.A (s + h) := by
  have ha := E.nonnegA s ⟨hs, by linarith⟩
  have hj := E.jumpA hs ht (by linarith)
  rw [add_sub_cancel_left] at hj
  exact (upperStep hN hK zero_le_one ha (mul_nonneg hn ha) hx he).trans (by linarith)

/-- Error coefficient for the scaled pending value at time `t`. -/
def cost (t : ℝ) : ℝ := D.a + E.Y t + E.A t + t * (2 + E.A 1)

theorem cost_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ E.cost t :=
  add_nonneg (add_nonneg (add_nonneg D.base (E.nonnegY t ht)) (E.nonnegA t ht))
    (mul_nonneg ht.1 (add_nonneg (by norm_num) (E.nonnegA 1 (right_mem_Icc.mpr zero_le_one))))

private theorem stepY {s h x b : ℝ} (hs : 0 ≤ s) (ht : s + h ≤ 1)
    (hn : 0 ≤ h) (he : 1 / (N : ℝ) = h) (hx : x ≤ E.Y s + h * E.cost s)
    (hb : b ≤ E.A (s + h) + h * E.A (s + h)) :
    step (D.competitor hN hK) (s + h) x + h * max D.a b ≤
      E.Y (s + h) + h * E.cost (s + h) := by
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs, by linarith⟩
  have ht' : s + h ∈ Icc (0 : ℝ) 1 := ⟨add_nonneg hs hn, ht⟩
  have hj := E.jumpY hs ht (by linarith)
  rw [add_sub_cancel_left] at hj
  have hm := E.monoA ht' (right_mem_Icc.mpr zero_le_one) ht
  have hm' := E.monoA hs' ht' (by linarith)
  have hmax : max D.a b ≤ max D.a (E.A s) + (E.A (s + h) - E.A s) + h * E.A 1 := by
    have hp := mul_le_mul_of_nonneg_left hm hn
    have hn' := mul_nonneg hn (E.nonnegA _ ht')
    exact max_le (by linarith [le_max_left D.a (E.A s)])
      (by linarith [le_max_right D.a (E.A s)])
  have hw := upperStep (D := D) hN hK ht'.1 (E.nonnegY s hs')
    (mul_nonneg hn (E.cost_nonneg hs')) hx he
  refine (add_le_add hw (mul_le_mul_of_nonneg_left hmax hn)).trans ?_
  unfold cost
  linarith only [hj]

private theorem discrete (j : ℕ) {h : ℝ} (hn : 0 ≤ h)
    (he : 1 / (N : ℝ) = h) (hj : j * h ≤ 1) :
    solo (D.competitor hN hK) j ≤ E.A (j * h) + h * E.A (j * h) ∧
    scaled D.a (D.competitor hN hK) h j ≤ E.Y (j * h) + h * E.cost (j * h) := by
  induction j with
  | zero =>
    rw [solo, scaled_zero, Nat.cast_zero, zero_mul, cost, zero_mul, add_zero]
    exact ⟨add_nonneg E.a0 (mul_nonneg hn E.a0),
      le_add_of_nonneg_of_le E.y0 (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right E.y0).trans (le_add_of_nonneg_right E.a0)) hn)⟩
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hj
    obtain ⟨ha, hy⟩ := ih (by linarith)
    have hs : 0 ≤ (j : ℝ) * h := by positivity
    have hA := E.stepA hN hK hs hj hn he ha
    rw [Nat.cast_succ, add_mul, one_mul, scaled_succ _ _ _ hn, add_mul, one_mul]
    exact ⟨hA, E.stepY hN hK hs hj hn he hy hA⟩

/-- No computation proportional to the number of competitors is needed. -/
theorem finite_le :
    online (D.witness hN hK) ≤ E.Y 1 + (1 / N) * E.cost 1 := by
  have he : (N : ℝ) * (1 / N) = 1 := by field_simp
  have h := (E.discrete hN hK N (by positivity) rfl he.le).2
  rw [he] at h
  exact (online_le_scaled _ _ _ _ he (by positivity)).trans h

end Envelope

end ProphetSeparation.Upper

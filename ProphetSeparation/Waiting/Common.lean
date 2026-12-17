module

public import ProphetSeparation.Waiting.Stretch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Common survival of two rules

Use the pointwise maximum of the two acceptance tables. Its entire loss
is bounded by their combined loss. Applying the intensity bound on the
full family gives a simultaneous survival estimate on every subfamily.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Wait

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n) (d : ℝ)


open Date
open Window (total cost cost_nn cost_take mean_mul mean_add stock_le_one stock_sub)

variable (a b : Rule n) (U : Finset (Fin n)) (i : Fin n) (x : ℝ) {t : ℝ}

/-- Accept with the larger of two probabilities. -/
def common : Rule n where
  accept j v u := max (a.accept j v u) (b.accept j v u)
  bounds j v u := ⟨(a.bounds j v u).1.trans (le_max_left _ _),
    max_le (a.bounds j v u).2 (b.bounds j v u).2⟩
  measurable j v := (a.measurable j v).max (b.measurable j v)
  right j v u := (a.right j v u).max (b.right j v u)

/-- Keep the action of one seed but use another table for the state weights. -/
def reweight (t : ℝ) :=
  total I b U (fun S ↦ cost x (a.accept i x t) (val I d S (1-t))) t

theorem reweight_le (hab : ∀ j v u, a.accept j v u ≤ b.accept j v u)
    (ht : t ∈ Icc (0:ℝ) 1) :
    reweight I d a b U i x t ≤ penalty I d a U i x t := by
  refine sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.mpr ht.2) S.card))
    (cost_nn _ _ (a.bounds i x t))
  refine prod_le_prod₀ (fun j _ ↦ (gone_mem I b j ht.1).1) fun j _ ↦ ?_
  exact intervalIntegral.integral_mono_on ht.1 ((reg_pass I b j).int _ _)
    ((reg_pass I a j).int _ _) fun _ _ ↦ mean_mono _ fun _ _ ↦ sub_le_sub le_rfl (hab _ _ _)

theorem common_cost (ht : t ∈ Icc (0:ℝ) 1) :
    reweight I d a (common a b) U i x t + reweight I d b (common a b) U i x t ≤
      penalty I d a U i x t + penalty I d b U i x t :=
  add_le_add (reweight_le I d a _ U i x (fun _ _ _ ↦ le_max_left _ _) ht)
    (reweight_le I d b _ U i x (fun _ _ _ ↦ le_max_right _ _) ht)

theorem common_loss (ht : t ∈ Icc (0:ℝ) 1) :
    loss I d (common a b) U t ≤ loss I d a U t + loss I d b U t := by
  unfold loss
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ ↦ ?_
  rw [← mean_add]
  refine mean_mono _ fun v _ ↦ le_trans ?_ (common_cost I d a b _ j v ht)
  rcases le_total (a.accept j v t) (b.accept j v t) with he | he
  · refine le_add_of_nonneg_of_le
      (Window.total_nn I (common a b) _ _ ht fun _ _ ↦ cost_nn _ _ (a.bounds j v t)) ?_
    simp only [penalty, reweight, common, max_eq_right he, le_refl]
  refine le_add_of_le_of_nonneg ?_
    (Window.total_nn I (common a b) _ _ ht fun _ _ ↦ cost_nn _ _ (b.bounds j v t))
  simp only [penalty, reweight, common, max_eq_left he, le_refl]

theorem expose_pending (g : Fin n → Finset (Fin n) → ℝ) (t : ℝ) :
    (1-t) * ∑ j ∈ U, total I a (U.erase j) (g j) t =
      total I a U (fun S ↦ ∑ j ∈ S, g j (S.erase j)) t := by
  rw [← Window.expose, total, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  simp only [mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have he : (1-t)*(1-t)^(S.card-1) = (1-t)^S.card := by
    rw [← pow_succ', Nat.sub_add_cancel (card_pos.mpr ⟨j, hj⟩)]
  rw [mass, ← he]
  ring

theorem mean_penalty (t : ℝ) :
    (I i).mean (fun v ↦ penalty I d a U i v t) =
      total I a U (fun S ↦ (I i).mean
        (fun v ↦ cost v (a.accept i v t) (val I d S (1-t)))) t := by
  unfold penalty Law.mean total
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem flow_intensity (ht : t ∈ Icc (0:ℝ) 1) :
    (1-t) * flow I a U t ≤
      total I a U (fun S ↦ intensity I d S (1-t)) t + 200*((1-t)*loss I d a U t) := by
  have hf : flow I a U t = ∑ i ∈ U, total I a (U.erase i) (fun _ ↦ trigger I a i t) t :=
    sum_congr rfl fun _ _ ↦ by rw [Window.total_const, mul_comm]
  unfold loss
  simp_rw [mean_penalty]
  rw [hf, expose_pending, expose_pending]
  unfold total
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun S _ ↦ ?_
  dsimp only
  rw [mul_left_comm (200:ℝ), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (mass_nn U I a S ht)
  rw [intensity, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ ↦ ?_
  rw [← mean_mul, ← mean_add]
  refine mean_mono _ fun v _ ↦ ?_
  rw [qualifies]
  split
  · linarith only [(a.bounds j v t).2, cost_nn v (val I d (S.erase j) (1-t)) (a.bounds j v t)]
  · rename_i hv
    linarith only [cost_take v (val I d (S.erase j) (1-t)) (a.accept j v t),
      mul_le_mul_of_nonneg_left (not_le.mp hv).le (a.bounds j v t).1]

variable {I d} {ε : ℝ}

theorem WaitTight.flow_bound (h : WaitTight I d ε) (ht : t ∈ Icc (0:ℝ) 0.05) :
    0.95 * flow I (common a b) U t ≤ 8 + 200*(loss I d a U t + loss I d b U t) := by
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have hd : 0.2 ≤ d*(1-t) := by
    linarith only [mul_le_mul h.drift (show 0.95 ≤ 1-t by linarith [ht.2])
      (by norm_num) h.rate]
  have he := flow_intensity I d (common a b) U ht'
  have hu := Window.total_mono I (common a b) U
    (fun S ↦ intensity I d S (1-t)) (g := fun _ ↦ 8) ht' fun S _ ↦
      (h.intensity_lt S ⟨sub_nonneg.mpr ht'.2, sub_le_self _ ht.1⟩ hd).le
  rw [Window.total_const] at hu
  have hp : 0 ≤ flow I (common a b) U t :=
    sum_nonneg fun i _ ↦ mul_nonneg (trigger_mem I _ i t).1 (stock_nn I _ _ ht')
  linarith only [he, hu, stock_le_one I (common a b) U ht'.1 ht'.2,
    mul_le_mul_of_nonneg_right ht.2 hp, common_loss I d a b U ht',
    mul_nonneg ht.1 (loss_nn I d (common a b) U ht')]

theorem loss_prefix (a : Rule n) (I : Instance n) (d : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ u in (0:ℝ)..t, loss I d a univ u) ≤ regret I d a := by
  rw [regret_eq]
  exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
      loss_nn I d a univ (Set.Ioc_subset_Icc_self hu)) ((reg_loss I d a univ).int _ _)

theorem WaitTight.common_survival (h : WaitTight I d ε)
    (hr : regret I d a + regret I d b ≤ 0.00001) (ht : t ∈ Icc (0:ℝ) 0.05) :
    0.47 ≤ stock I (common a b) U t := by
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have ha := (reg_loss I d a univ).int 0 t
  have hb := (reg_loss I d b univ).int 0 t
  have he := intervalIntegral.integral_mono_on ht.1
    (((reg_flow I (common a b) univ).int _ _).const_mul 0.95)
    ((intervalIntegrable_const (c := (8:ℝ))).add ((ha.add hb).const_mul 200))
    (fun u hu ↦ h.flow_bound a b univ ⟨hu.1, hu.2.trans ht.2⟩)
  rw [intervalIntegral.integral_const_mul, integral_flow I _ _ ht.1, Window.stock_zero,
    intervalIntegral.integral_add intervalIntegrable_const ((ha.add hb).const_mul _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ha hb] at he
  refine le_trans ?_ (stock_sub I (common a b) univ (subset_univ U) ht')
  linarith only [he, hr, ht.2, loss_prefix a I d ht', loss_prefix b I d ht']

theorem WaitTight.disagreement (h : WaitTight I d ε)
    (hr : regret I d a + regret I d b ≤ 0.00001) (ht : t ∈ Icc (0:ℝ) 0.05) :
    0.47 * (|a.accept i x t - b.accept i x t| * |live I d (common a b) U t - x|) ≤
      penalty I d a U i x t + penalty I d b U i x t := by
  have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  let z := live I d (common a b) U t
  have he : |a.accept i x t - b.accept i x t| * |z - x| ≤
      cost x (a.accept i x t) z + cost x (b.accept i x t) z := by
    rw [← abs_mul, abs_le]
    have hx (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) : 0 ≤ cost x p z := cost_nn _ _ hp
    have ha := hx _ (a.bounds i x t)
    have hb := hx _ (b.bounds i x t)
    unfold cost at ha hb ⊢
    constructor <;> linarith only [ha, hb]
  refine le_trans (mul_le_mul (h.common_survival a b U hr ht) he
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (stock_nn I _ U (Set.Ico_subset_Icc_self ht'))) ?_
  rw [mul_add]
  exact (add_le_add
    (Window.mean_cost I (common a b) U x (fun S ↦ val I d S (1-t)) (a.accept i x t) ht')
    (Window.mean_cost I (common a b) U x (fun S ↦ val I d S (1-t)) (b.accept i x t) ht')).trans
    (common_cost I d a b U i x (Set.Ico_subset_Icc_self ht'))

end ProphetSeparation.Wait

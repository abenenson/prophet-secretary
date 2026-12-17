module

public import ProphetSeparation.Waiting.Charge
public import ProphetSeparation.Date.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Comparing the posterior laws of pending labels

The conditional law on the other labels factors after survival. The two
calculations below use only the one-coordinate formula `mean_insert` and
the deletion inequality for a fixed continuation.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Wait

open Finset MeasureTheory
open Set (Icc Ico Ici Ioo)

variable {n : ℕ} (I : Instance n) (d : ℝ)


open Date
open Window (total liveMean Controlled stock_pos stock_le_one)

variable (a b : Rule n) {U V K : Finset (Fin n)} {s t : ℝ}

/-- Conditional on survival, the probability that a label has yet to arrive. -/
def pending (i : Fin n) (t : ℝ) := (1-t) / survive I a i t

variable (f : Finset (Fin n) → ℝ)


theorem survive_pos (i : Fin n) (ht : t ∈ Ico (0 : ℝ) 1) : 0 < survive I a i t := by
  exact (sub_pos.mpr ht.2).trans_le (survive_mem I a i ht.1).1

theorem pending_mem (i : Fin n) (ht : t ∈ Ico (0 : ℝ) 1) :
    pending I a i t ∈ Icc (1-t) 1 := by
  have hp := survive_pos I a i ht
  have hm := survive_mem I a i ht.1
  exact ⟨le_div_iff₀ hp |>.mpr (mul_le_of_le_one_right (sub_nonneg.mpr ht.2.le) hm.2),
    (div_le_one hp).mpr hm.1⟩

theorem pending_anti (i : Fin n) : AntitoneOn (pending I a i) (Ico 0 1) := by
  intro s hs t ht hst
  refine (div_le_div_iff₀ (survive_pos I a i ht) (survive_pos I a i hs)).mpr ?_
  rw [survive_eq, survive_eq]
  have he := mul_le_mul (sub_le_sub_left hst 1) (sub_nonneg.mp (gone_diff I a i hst).1)
    (gone_mem I a i hs.1).1 (sub_nonneg.mpr hs.2.le)
  linarith only [he]

theorem mean_insert {i : Fin n} (hi : i ∉ U) (ht : t ∈ Ico (0 : ℝ) 1) :
    liveMean I a (insert i U) f t =
      (1 - pending I a i t) * liveMean I a U f t +
      pending I a i t * liveMean I a U (fun S ↦ f (insert i S)) t := by
  have hp := survive_pos I a i ht
  have hz := stock_pos I a U ht
  rw [liveMean, Window.total_insert I a hi,
    show stock I a (insert i U) t = survive I a i t * stock I a U t from prod_insert hi,
    pending, liveMean, liveMean]
  field_simp
  rw [survive_eq]
  ring

theorem mean_shift (hf : Monotone f) (i : Fin n) (ht : t ∈ Ico (0 : ℝ) 1) :
    liveMean I a U f t ≤ liveMean I a U (fun S ↦ f (insert i S)) t := by
  exact Window.live_mono I a U _ (Set.Ico_subset_Icc_self ht)
    fun S _ ↦ hf (subset_insert i S)

/-- More pending labels, in the sense of the one-dimensional marginals, increase
the conditional expectation of every increasing observable. -/
theorem posterior_mono (hf : Monotone f) (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (hp : ∀ i ∈ U, pending I a i s ≤ pending I b i t) :
    liveMean I a U f s ≤ liveMean I b U f t := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp [liveMean, total, mass, past, stock]
  | @insert i U hi ih =>
    have hm := pending_mem I a i hs
    have hl := (sub_nonneg.mpr hs.2.le).trans hm.1
    have hx := hp i (mem_insert_self _ _)
    have hy := fun j hj ↦ hp j (mem_insert_of_mem hj)
    rw [mean_insert I a f hi hs, mean_insert I b f hi ht]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih f hf hy) (sub_nonneg.mpr hm.2))
      (mul_le_mul_of_nonneg_left (ih (fun S ↦ f (insert i S))
        (fun _ _ h ↦ hf (insert_subset_insert i h)) hy) hl)).trans ?_
    have hd := mul_nonneg (sub_nonneg.mpr hx)
      (sub_nonneg.mpr (mean_shift I b f (U := U) hf i ht))
    linarith only [hd]

theorem posterior_subset (hf : Monotone f) (hu : U ⊆ V) (ht : t ∈ Ico (0 : ℝ) 1) :
    liveMean I a U f t ≤ liveMean I a V f t := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases hu.eq_or_ssubset with rfl | he
    · exact le_rfl
    obtain ⟨i, hi, hx⟩ := exists_of_ssubset he
    refine (ih _ (erase_ssubset hi) (subset_erase.mpr ⟨hu, hx⟩)).trans ?_
    conv_rhs => rw [← insert_erase hi, mean_insert I a f (notMem_erase i V) ht]
    have hd := mul_nonneg ((sub_nonneg.mpr ht.2.le).trans (pending_mem I a i ht).1)
      (sub_nonneg.mpr (mean_shift I a f (U := V.erase i) hf i ht))
    linarith only [hd]

/-- Stop accepting at date `s`. Survival remains fixed, so all posterior
marginals shrink by the same factor. -/
def freeze (s : ℝ) : Rule n :=
  Date.switch s a (Date.fixed (fun _ _ ↦ 0) (by simp))

theorem freeze_survive (i : Fin n) (hs : 0 ≤ s) (hst : s ≤ t) :
    survive I (freeze a s) i t = survive I a i s := by
  rw [survive, survive]
  refine congrArg (1 - ·) (congrArg (I i).mean (funext fun x ↦ ?_))
  have h := (freeze a s).reg i x
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.int 0 s) (h.int s t)]
  have he : (∫ u in (0 : ℝ)..s, (freeze a s).accept i x u) =
      ∫ u in (0 : ℝ)..s, a.accept i x u :=
    intervalIntegral.integral_congr_Ioo_of_le hs fun _ hu ↦ ite_eq_left hu.2
  have hz : (∫ u in s..t, (freeze a s).accept i x u) = ∫ _ in s..t, (0 : ℝ) :=
    intervalIntegral.integral_congr_Ioo_of_le hst fun _ hu ↦ ite_eq_right (not_lt.mpr hu.1.le)
  simp [he, hz]

/-- Simultaneous thinning. If the second posterior retains at least a fraction
`q` of each marginal, its mean retains that fraction for a controlled function. -/
theorem posterior_ratio (hf : Controlled U f)
    (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hp : ∀ i ∈ U, q * pending I a i s ≤ pending I b i t) :
    q * liveMean I a U f s ≤ liveMean I b U f t := by
  let u := 1 - q * (1-s)
  have hx : s ≤ u := by
    unfold u
    linarith only [mul_le_of_le_one_left (sub_nonneg.mpr hs.2.le) hq']
  have hu : u ∈ Ico (0 : ℝ) 1 :=
    ⟨hs.1.trans hx, sub_lt_self _ (mul_pos hq (sub_pos.mpr hs.2))⟩
  have h₁ : liveMean I a U f s ≤ liveMean I (freeze a s) U f s := by
    refine posterior_mono I a _ f hf.1 hs hs fun i _ ↦ ?_
    rw [pending, pending, freeze_survive I a i hs.1 le_rfl]
  have h₂ : liveMean I (freeze a s) U f u ≤ liveMean I b U f t := by
    refine posterior_mono I _ b f hf.1 hu ht fun i hi ↦ ?_
    rw [pending, freeze_survive I a i hs.1 hx, show 1-u = q*(1-s) from sub_sub_cancel _ _,
      mul_div_assoc]
    exact hp i hi
  refine ((mul_le_mul_of_nonneg_left h₁ hq.le).trans ?_).trans h₂
  have he := (Window.live_bounds I (freeze a s) U f hf hs.1 hu.2 hx).2
  rw [show 1-u = q*(1-s) from sub_sub_cancel _ _, mul_comm q, mul_assoc] at he
  exact le_of_mul_le_mul_left he (sub_pos.mpr hs.2)

/-- Bound on the losses for a posterior with additional labels always present. -/
theorem controlled_net (U K : Finset (Fin n)) (hK : Disjoint U K) {h : ℝ} (hh : 0 ≤ h) :
    Controlled U (fun S ↦ net I d (S ∪ K) h) := by
  refine ⟨fun _ _ hs ↦ net_mono_set I d hh (union_subset_union hs (Subset.refl _)),
    fun S hS ↦ ?_⟩
  refine le_trans ?_ (drops_net I d (S ∪ K) hh)
  have hk := Disjoint.mono_left hS hK
  rw [sum_union hk]
  refine le_add_of_le_of_nonneg (sum_le_sum fun i hi ↦ ?_)
    (sum_nonneg fun i _ ↦ sub_nonneg.mpr (net_erase I d i hh _))
  have hn : i ∉ K := disjoint_left.mp hk hi
  rw [show (S ∪ K).erase i = S.erase i ∪ K by ext; simp; grind]

theorem price_anti (hd : 0 ≤ d) (U K : Finset (Fin n)) :
    AntitoneOn (price I d a U K) (Ico 0 1) := by
  intro s hs t ht hst
  refine (Window.live_mono I a U _ (Set.Ico_subset_Icc_self ht)
    (g := fun S ↦ val I d (S ∪ K) (1-s))
    (fun S _ ↦ val_mono_time I d hd _ (sub_le_sub_left hst 1))).trans ?_
  exact Window.live_anti I a U _ (fun _ _ h ↦
    val_mono_set I d (sub_nonneg.mpr hs.2.le) (union_subset_union h (Subset.refl _))) hs ht hst

theorem live_anti (hd : 0 ≤ d) (U : Finset (Fin n)) :
    AntitoneOn (live I d a U) (Ico 0 1) := by
  simpa only [show price I d a U ∅ = live I d a U from funext (price_empty I d a U)] using
    price_anti I d a hd U ∅

theorem mean_add_const (x : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    liveMean I a U (fun S ↦ f S + x) t = liveMean I a U f t + x := by
  have he : total I a U (fun S ↦ f S + x) t =
      total I a U f t + total I a U (fun _ ↦ x) t := by
    simp only [total, mul_add, sum_add_distrib]
  rw [liveMean, he, Window.total_const, add_div, mul_div_cancel_left₀ _ (stock_pos I a U ht).ne']
  rfl

/-- Price after thinning labels and shortening the horizon by at most the same fraction. -/
theorem price_ratio (hd : 0 ≤ d) (hK : Disjoint U K)
    (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) (hst : s ≤ t)
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hu : q*(1-s) ≤ 1-t)
    (hp : ∀ i ∈ U, q * pending I a i s ≤ pending I b i t) :
    q * price I d a U K s ≤ price I d b U K t := by
  unfold price val
  rw [mean_add_const I a _ _ hs, mean_add_const I b _ _ ht, mul_add]
  refine add_le_add ?_ (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hu hd)
  have hf := controlled_net I d U K hK (sub_nonneg.mpr hs.2.le)
  exact (posterior_ratio I a b _ hf hs ht hq hq' hp).trans
    (Window.live_mono I b U _ (Set.Ico_subset_Icc_self ht) fun S _ ↦
      net_anti_time I d hd _ (sub_le_sub_left hst 1))

theorem price_cont (U K : Finset (Fin n)) :
    ContinuousOn (price I d a U K) (Ico (0 : ℝ) 1) := by
  have he : Continuous (fun t ↦ total I a U (fun S ↦ val I d (S ∪ K) (1-t)) t) := by
    exact continuous_finsetSum _ fun S _ ↦ (Window.cont_mass I a U S).mul
      ((cont_val I d (S ∪ K)).comp (continuous_const.sub continuous_id'))
  exact he.continuousOn.div (cont_stock I a U).continuousOn fun _ ht ↦ (stock_pos I a U ht).ne'

theorem live_cont (U : Finset (Fin n)) : ContinuousOn (live I d a U) (Ico (0 : ℝ) 1) := by
  simpa only [show price I d a U ∅ = live I d a U from funext (price_empty I d a U)] using
    price_cont I d a U ∅

variable {I d} {ε : ℝ}

theorem WaitTight.rate (h : WaitTight I d ε) : 0 ≤ d := by
  exact le_trans (by norm_num) h.drift

theorem WaitTight.val_le (h : WaitTight I d ε) (S : Finset (Fin n))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : val I d S u ≤ 0.723 := by
  exact (val_mono_set I d hu.1 (subset_univ S)).trans
    ((val_mono_time I d h.rate _ hu.2).trans (h.barrier.le.trans (by norm_num)))

theorem WaitTight.price_le (h : WaitTight I d ε) (U K : Finset (Fin n))
    (ht : t ∈ Ico (0 : ℝ) 1) : price I d a U K t ≤ 0.723 := by
  refine (Window.live_le I a U _ (fun _ _ hx ↦ val_mono_set I d (sub_nonneg.mpr ht.2.le)
    (union_subset_union hx (Subset.refl K))) ht).trans ?_
  exact h.val_le _ ⟨sub_nonneg.mpr ht.2.le, sub_le_self _ ht.1⟩

theorem WaitTight.live_le (h : WaitTight I d ε) (U : Finset (Fin n))
    (ht : t ∈ Ico (0 : ℝ) 1) : live I d a U t ≤ 0.723 := by
  rw [← price_empty]
  exact h.price_le a _ _ ht

/-- The denominator is the time remaining at the earlier date. -/
theorem WaitTight.price_drop (h : WaitTight I d ε) (hK : Disjoint U K)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1) :
    (1-s) * (price I d a U K s - price I d a U K t) ≤ 0.723 * (t-s) := by
  have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs, hst.trans_lt ht⟩
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨hs.trans hst, ht⟩
  have hd := sub_pos.mpr hs'.2
  have hj := sub_pos.mpr ht
  have hx := price_ratio I d a a h.rate hK hs' ht' hst (div_pos hj hd)
    ((div_le_one hd).mpr (sub_le_sub_left hst _)) (div_mul_cancel₀ _ hd.ne').le
  have he (i : Fin n) (_hi : i ∈ U) :
      (1-t)/(1-s) * pending I a i s ≤ pending I a i t := by
    rw [pending, pending, ← mul_div_assoc, div_mul_cancel₀ _ hd.ne']
    exact div_le_div_of_nonneg_left hj.le (survive_pos I a i ht') (survive_anti I a i hst)
  have hr := hx he
  rw [div_mul_eq_mul_div, div_le_iff₀ hd] at hr
  linarith only [hr, mul_le_mul_of_nonneg_right (h.price_le a U K hs') (sub_nonneg.mpr hst)]

theorem WaitTight.live_drop (h : WaitTight I d ε) (U : Finset (Fin n))
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1) :
    (1-s) * (live I d a U s - live I d a U t) ≤ 0.723 * (t-s) := by
  simpa only [price_empty] using h.price_drop a (disjoint_empty_right (s := U)) hs hst ht

variable (I d)

/-- The posterior at the earlier date can run the other table with increased
waiting reward. The terminal stock gives a lower bound on the resulting gain. -/
theorem posteriorTransport (hd : 0 ≤ d) (hu : U ⊆ V)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1)
    (hp : ∀ i ∈ U, pending I a i t ≤ pending I b i s)
    {f : ℝ} (hf : f ≤ stock I a U 1) :
    d * f * (t-s) - gap I d a U t ≤
      stock I a U t * (live I d b V s - live I d a U t) := by
  have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs, hst.trans_lt ht⟩
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨hs.trans hst, ht⟩
  let e := d*(1-s)/(1-t)
  have he : e*(1-t) = d*(1-s) := div_mul_cancel₀ _ (sub_pos.mpr ht).ne'
  have hde : d ≤ e := (le_div_iff₀ (sub_pos.mpr ht)).mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hst 1) hd)
  have hm : Monotone (fun S ↦ val I d S (1-s)) :=
    fun _ _ h ↦ val_mono_set I d (sub_nonneg.mpr hs'.2.le) h
  have hx : live I e a U t ≤ live I d b V s := by
    unfold live
    simp only [val_eq_of_mul_eq I e d _ he]
    exact (posterior_mono I a b _ hm ht' hs' hp).trans (posterior_subset I b _ hm hu hs')
  have hb := gap_nn I e a U (Set.Ico_subset_Icc_self ht')
  rw [gap, live_eq I e a U ht', tailPay_eq] at hb
  have hw : (1-t)*f ≤ ∫ u in t..1, stock I a U u := by
    have h := intervalIntegral.integral_mono_on (μ := volume) ht.le (intervalIntegrable_const (c := f))
      ((cont_stock I a U).intervalIntegrable _ _) fun u hu ↦ hf.trans
        (Window.stock_antiOn I a U ⟨ht'.1.trans hu.1, hu.2⟩ ⟨zero_le_one, le_rfl⟩ hu.2)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h
  rw [gap, live_eq I d a U ht', tailPay_eq]
  linarith only [hb, mul_le_mul_of_nonneg_left hx (stock_pos I a U ht').le,
    mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hde), congrArg (· * f) he]

end ProphetSeparation.Wait

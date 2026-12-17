module

public import ProphetSeparation.Online.TwoPlay
public import ProphetSeparation.Online.TwoStrip
public import ProphetSeparation.Online.TwoRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Averaging the rare successes

At fixed clocks, the gain assigned to one rare label is supported on
its being the unique rare success. The linear lower bound on this gain
uses only finite differences of the unit success probabilities.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Online.Rare
open WidthBarrier MeasureTheory Finset

variable {n m N k S : ℕ} (D : Pool n m N)

private lemma half_real (he : Even m) : ((m/2 : ℕ):ℝ) = (m:ℝ)/2 := by
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_comm]
  exact_mod_cast Nat.mul_div_cancel' he.two_dvd

private lemma quarter (hm : 2 ≤ m) (he : Even m) : 1/4 ≤ miss m ^ m := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn : -2 ≤ -(1/(m:ℝ)) := by have := (miss_mem hm).1; unfold miss at this; linarith
  have hh : 1/2 ≤ miss m ^ (m/2) := by
    refine le_trans ?_ (one_add_mul_le_pow hn (m/2))
    rw [half_real he]
    field_simp
    linarith
  have h : miss m ^ m = (miss m ^ (m/2))^2 := by
    rw [← pow_mul,mul_comm (m/2),Nat.mul_div_cancel' he.two_dvd]
  rw [h]
  nlinarith

private lemma drop (hm : 2 ≤ m) (he : Even m) {s r : ℕ} (hs : s ≤ r) (hr : r ≤ m) :
    ((r:ℝ)-s) / (4*m) ≤ miss m ^ s - miss m ^ r := by
  have h := miss_mem hm
  induction r, hs using Nat.le_induction with
  | base => simp
  | succ r _ ih =>
    have hu := (quarter hm he).trans (pow_le_pow_of_le_one h.1.le h.2.le
      (show r ≤ m by omega))
    have hh : 1 / (4*(m:ℝ)) ≤ miss m ^ r - miss m ^ (r+1) := by
      rw [pow_succ,← mul_one_sub,show 1 - miss m = 1/(m:ℝ) by simp [miss]]
      convert mul_le_mul_of_nonneg_right hu (show 0 ≤ 1/(m:ℝ) by positivity) using 1
      ring
    push_cast
    rw [show (r:ℝ)+1-s = (r-s:ℝ)+1 by ring,add_div]
    exact (add_le_add (ih (by omega)) hh).trans_eq (by ring)

/-- The scalar loss at the midpoint, expressed in units of the linear
pending count. A rejection indicator of zero allows the policy the
intermediate price even if it previously stopped at zero. -/
private lemma slope (hm : 2 ≤ m) (he : Even m) {r : ℕ} (hr : r ≤ m)
    {f : ℝ} (hf : f ∈ Set.Icc (0:ℝ) 1) :
    (max ((r:ℝ) - m/2) 0 - f*((r:ℝ) - m/2)) / (16*m) ≤
      ((if 2*r < m then 0 else 1) - f) *
        (miss m ^ (m-r) * (miss m ^ (m/2) - miss m ^ r)) := by
  have h := miss_mem hm
  have hp := (quarter hm he).trans
    (pow_le_pow_of_le_one h.1.le h.2.le (Nat.sub_le m r))
  have h2 := Nat.mul_div_cancel' he.two_dvd
  split
  next hl =>
    have hs : r ≤ m/2 := by omega
    have hx := drop hm he hs (by omega)
    rw [half_real he] at hx
    have hu : (r:ℝ) ≤ m/2 := by rw [← half_real he]; exact_mod_cast hs
    rw [max_eq_right (sub_nonpos.mpr hu)]
    have h₀ := mul_le_mul hp hx (div_nonneg (sub_nonneg.mpr hu) (by positivity))
      (pow_nonneg h.1.le _)
    convert mul_le_mul_of_nonneg_left h₀ hf.1 using 1 <;> ring
  next hl =>
    have hs : m/2 ≤ r := by omega
    have hx := drop hm he hs hr
    rw [half_real he] at hx
    have hu : (m:ℝ)/2 ≤ r := by rw [← half_real he]; exact_mod_cast hs
    rw [max_eq_left (sub_nonneg.mpr hu)]
    have h₀ := mul_le_mul hp hx (div_nonneg (sub_nonneg.mpr hu) (by positivity))
      (pow_nonneg h.1.le _)
    convert mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hf.2) using 1
    ring

/-- Probability of a specified unique rare success. -/
def singletonMass (m N : ℕ) := chance m N * (1-chance m N)^N

theorem singletonMass_pos (hm : 2 ≤ m) (N : ℕ) : 0 < singletonMass m N := by
  have h := chance_mem hm N
  exact mul_pos h.1 (pow_pos (sub_pos.mpr h.2) _)

private lemma singleton_lower (hm : 2 ≤ m) (N : ℕ) :
    gamma m * (1-gamma m) ≤ ((N:ℝ)+1) * singletonMass m N := by
  have hp := chance_mem hm N
  have hx : ((N:ℝ)+1)*chance m N = gamma m := mul_div_cancel₀ _ (by positivity)
  rw [singletonMass,← mul_assoc,hx]
  refine mul_le_mul_of_nonneg_left ?_ (gamma_mem hm).1.le
  have h := one_add_mul_le_pow (show -2 ≤ -chance m N by linarith [hp.2]) N
  exact le_trans (by linarith [hp.1]) (show 1 + (N:ℝ)*(-chance m N) ≤
    (1-chance m N)^N by simpa [sub_eq_add_neg] using h)

theorem pairs_mean : (∫ v, pairs D v ∂marks D) ≤ gamma m ^ 2 / 2 := by
  have hrow (j) (hj : j ∈ D.B) :
      (∫ v, ∑ i ∈ D.B.erase j, event {j,i} ∅ v ∂marks D) =
        (N:ℝ)*chance m N ^ 2 := by
    rw [integral_finsetSum _ (fun i _ ↦ marks_integrable D _)]
    have h (i) (hi : i ∈ D.B.erase j) :
        (∫ v, event {j,i} ∅ v ∂marks D) = chance m N ^ 2 := by
      obtain ⟨hne,hi'⟩ := mem_erase.mp hi
      simpa [card_pair hne.symm] using event_mean D {j,i} ∅ ∅
        (insert_subset hj (singleton_subset_iff.mpr hi'))
        (empty_subset _) (empty_subset _) (by simp)
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,card_erase_of_mem hj,D.rare,Nat.add_sub_cancel]
  unfold pairs
  rw [integral_div,integral_finsetSum _ (fun j _ ↦ marks_integrable D _),
    sum_congr rfl hrow,sum_const,nsmul_eq_mul,D.rare,Nat.cast_add,Nat.cast_one]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  calc
    _ ≤ ((N:ℝ)+1)*(((N:ℝ)+1)*chance m N^2) := by gcongr; linarith
    _ = gamma m ^ 2 := by unfold chance; field_simp

variable (C : Controller n k S)

/-- Linearized loss in the hidden-count prediction problem. -/
def score (j : Fin n) (x : Draw n) :=
  let u := pendingCount (x j) D.R x - (m:ℝ)/2
  max u 0 - disagreement C none j true x (planted m j) * u

private lemma single_mean (he : Even m) (x : Draw n) (j : Fin n) (hj : j ∈ D.B) :
    singletonMass m N * (score D C j x / (16*m)) ≤
      ∫ v, singleGain D C x j v ∂marks D := by
  have h (E : Finset (Fin n)) (hE : E ⊆ D.R) :
      (∫ v, event {j} (D.B.erase j ∪ E) v ∂marks D) =
        singletonMass m N * miss m ^ E.card := by
    simpa [singletonMass,card_erase_of_mem hj,D.rare] using
      event_mean D {j} (D.B.erase j) E (by simp [hj]) (erase_subset _ _) hE (by simp)
  have hr : later D x j ⊆ D.R := filter_subset _ _
  have hR := (card_le_card hr).trans_eq D.units
  have hf : disagreement C none j true x (planted m j) ∈ Set.Icc (0:ℝ) 1 := by
    simp only [disagreement]
    split <;> simp
  have hm : miss m ^ m = miss m ^ (m - (later D x j).card) * miss m ^ (later D x j).card := by
    rw [← pow_add,Nat.sub_add_cancel hR]
  have hs := mul_le_mul_of_nonneg_left (slope D.size he hR hf)
    (singletonMass_pos D.size N).le
  unfold singleGain
  rw [integral_const_mul,integral_sub (marks_integrable D _) (marks_integrable D _),
    integral_const_mul,h (early D x j) sdiff_subset,h _ (Subset.refl _),early,
    card_sdiff_of_subset hr,D.units,hm]
  unfold score
  rw [← pendingSet_card]
  refine hs.trans_eq ?_
  unfold price delta
  ring

private lemma date_mean (he : Even m) (hN : 901*m ≤ N) (hk : 900*k ≤ m)
    (hs : Real.log ((S:ℝ)+1) ≤ (Nat.log 2 m:ℝ)/7200) (j : Fin n) (hj : j ∈ D.B) :
    (1:ℝ)/1000 ≤ ∫ x, score D C j x ∂dates n := by
  have hz : (D.B.erase j).card = N := by rw [card_erase_of_mem hj,D.rare,Nat.add_sub_cancel]
  exact sure_strip D.size he hN D.R (D.B.erase j) D.units hz
    (D.apart.mono_right (erase_subset _ _)) j (by simp [(rare_iff D j).mp hj])
    (planted m j) C hk hs

private lemma average_marks (he : Even m) (x : Draw n) (hx : Function.Injective x) :
    singletonMass m N * ((∑ j ∈ D.B, score D C j x) / (16*m)) - gamma m ^ 2 / 2 ≤
      ∫ v, payoff (comparator D) (x,v) - payoff (C.policy none) (x,v) ∂marks D := by
  have hp := integral_mono_ae (marks_integrable D _) (marks_integrable D _)
    ((valid_ae D).mono fun v hv ↦ path_bound D x v C hx hv)
  rw [integral_sub (marks_integrable D _) (marks_integrable D _),
    integral_finsetSum _ (fun j _ ↦ marks_integrable D _)] at hp
  refine le_trans (sub_le_sub ?_ (pairs_mean D)) hp
  rw [Finset.sum_div,mul_sum]
  exact sum_le_sum (single_mean D C he x)

private lemma average_lower (hm : 2 ≤ m) (N : ℕ) :
    gamma m ^ 2 ≤ singletonMass m N * ((((N:ℝ)+1)*(1/1000)) / (16*m)) -
      gamma m ^ 2 / 2 := by
  have he : singletonMass m N * ((((N:ℝ)+1)*(1/1000)) / (16*m)) =
      ((N:ℝ)+1) * singletonMass m N * (2 * gamma m) := by unfold gamma; ring
  rw [he]
  have hg := gamma_mem hm
  have hb := mul_le_mul_of_nonneg_right (singleton_lower hm N)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hg.1.le)
  linarith only [hb,mul_le_mul_of_nonneg_left hg.2 (sq_nonneg (gamma m))]

/-- Average over the independent clocks last. The predictor estimate is
applied separately to each possible identity of the unique rare success. -/
theorem regret (he : Even m) (hN : 901*m ≤ N) (hk : 900*k ≤ m)
    (hs : Real.log ((S:ℝ)+1) ≤ (Nat.log 2 m:ℝ)/7200) :
    C.reward (offers D) none + gamma m ^ 2 ≤ General.online (offers D) := by
  have hc := Controller.integrable_payoff (offers D) C none
  have hp := payoff_integrable _ (offers D) (compare_borel D)
  have hi := hp.sub hc
  have hm := date_mean D C he hN hk hs
  have hj (j : Fin n) (h : j ∈ D.B) : Integrable (score D C j) (dates n) := by
    by_contra hn
    have hl := hm j h
    rw [integral_undef hn] at hl
    norm_num at hl
  have ht := ((integrable_finsetSum D.B hj).div_const (16*(m:ℝ))).const_mul (singletonMass m N)
  have hu := integral_mono_ae (ht.sub (integrable_const (gamma m^2/2))) hi.integral_prod_left
    (distinct_dates.mono fun x hx ↦ average_marks D C he x hx)
  rw [integral_sub' ht (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_div,integral_finsetSum D.B hj] at hu
  have h := (General.reward_le_online (offers D) (compare_admissible D))
  rw [← timedReward_liftPolicy _ _ (compare_admissible D)] at h
  refine le_trans ?_ h
  rw [add_comm,← le_sub_iff_add_le,Controller.reward,timedReward,timedReward,
    ← integral_sub' hp hc]
  erw [integral_prod _ hi]
  refine (average_lower D.size N).trans (le_trans ?_ hu)
  refine sub_le_sub ?_ le_rfl
  have hsum := sum_le_sum hm
  rw [sum_const,nsmul_eq_mul,D.rare,Nat.cast_add,Nat.cast_one] at hsum
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum (by positivity))
    (singletonMass_pos D.size N).le

end ProphetSeparation.Online.Rare

namespace ProphetSeparation.Online
open WidthBarrier Real

/-- Exactly two nondegenerate laws force a same-instance online regret
of at least the square of the expected rare count. One finite instance
works simultaneously for every indicated state and designation budget,
including controllers that observe dates. -/
theorem two_law_regret {m N : ℕ} (hm : 2 ≤ m) (he : Even m) (hN : 901*m ≤ N) :
    ∃ I : Instance (m+N+1), let J := General.embed I
    LawTypes 2 J ∧ ¬ LawTypes 1 J ∧
    (∀ i, 0 < J.law i {0} ∧ J.law i {0} < 1) ∧
    0 < General.online J ∧ General.online J ≤ 1 ∧
    ∀ k S : ℕ, 900*k ≤ m → log ((S:ℝ)+1) ≤ (Nat.log 2 m:ℝ)/7200 →
    ∀ C : Controller (m+N+1) k S,
      C.reward J none + (1/(32000*(m:ℝ)))^2 ≤ General.online J := by
  obtain ⟨D⟩ := Rare.pool_exists (N := N) hm
  exact ⟨Rare.game D,(Rare.law_types D).1,(Rare.law_types D).2,Rare.nondegenerate D,
    Rare.online_pos D,Rare.online_le D,fun _ _ hk hs C ↦ Rare.regret D C he hN hk hs⟩

/-- With any fixed allowance of at least two distinct laws, logarithmically
many writable bits are necessary and sufficient for relative approximation
of the same instance's online optimum. The scale includes exact optimality.
The lower bound allows dates, and the upper bound supplies date-free controllers. -/
theorem fixed_law_bits {r : ℕ} (hr : 2 ≤ r) :
    ∃ a b T₀ : ℝ, 0 < a ∧ 0 < b ∧ 3 ≤ T₀ ∧ ∀ n : ℕ, ∀ ε : ℝ, 0 ≤ ε →
      T₀ ≤ budgetScale n ε →
      (∀ d : ℕ, sufficient n r ε d → a * logb 2 (budgetScale n ε) ≤ d) ∧
      ∃ d : ℕ, (d:ℝ) ≤ b * logb 2 (budgetScale n ε) ∧ sufficientDateFree n r ε d :=
  fixed_law_bits_of_regret (fun hm he hN ↦ two_law_regret hm he hN) hr

end ProphetSeparation.Online

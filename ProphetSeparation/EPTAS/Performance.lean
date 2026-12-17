module

public import ProphetSeparation.Online.Result
import ProphetSeparation.Winner
public import ProphetSeparation.Flags.Result
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Performance of the finite grid and flag table

All thresholds are in original mark units. The uniform-flag construction
uses η = ε/100, J = ⌈4/η⌉, B = η⁻¹⁰ and q = (J−j)ηM. The scan uses strict
tail counts with cap B^j. A positive price reserves ⌈η⁷ n / B^j⌉ arrivals.
The bracket is [w−14ηM, w+ηM] before clipping the lower endpoint at zero.

The scale M is the expected maximum (prophet I). The preprocessing theorem
prepare_scale separately identifies this with the computed grid integral.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.EPTAS
open Finset Online Flags
open Online.Market

variable {n : ℕ} {I : Instance n} {η M A x s δ : ℝ}

def levels (η : ℝ) := ⌈4/η⌉₊
def base (η : ℝ) := (1/η)^10
def cap (η : ℝ) (j : ℕ) := (base η)^j
def price (η M : ℝ) (j : ℕ) := ((levels η - j : ℕ) : ℝ) * (η*M)

section Sampling
open Real Online.SumBound

private theorem large_inv (h : 0 < η) (he : η ≤ 1/100) : 100 ≤ 1/η :=
  Scan.large h he

theorem cap_ge (h : 0 < η) (he : η ≤ 1/100) (j : ℕ) : 1 ≤ cap η j :=
  one_le_pow₀ (one_le_pow₀ (by linarith [large_inv h he]))

theorem cap_log (h : 0 < η) (he : η ≤ 1/100) {j : ℕ} (hj : j ≤ levels η) :
    log (1+4*cap η j) ≤ 12/η^2 := by
  let z := 1/η
  have hz : 100 ≤ z := large_inv h he
  have hzp : 0 < z := by linarith
  have hc := cap_ge h he j
  have hj' : (j : ℝ) ≤ 5*z := by
    refine (Nat.cast_le.mpr hj).trans ?_
    have hi : (levels η : ℝ) < 4/η+1 := Nat.ceil_lt_add_one (by positivity)
    rw [show 4/η = 4*z by unfold z; ring] at hi
    linarith
  have hl : log z ≤ z/5 := by
    have ha := log_le_sub_one_of_pos (by positivity : 0 < z/10)
    rw [log_div hzp.ne' (by norm_num)] at ha
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  refine (log_le_log (by linarith : 0 < 1+4*cap η j)
    (by linarith : 1+4*cap η j ≤ 5*cap η j)).trans ?_
  rw [log_mul (by norm_num) (by linarith), cap, base, log_pow, log_pow]
  rw [show (12:ℝ)/η^2 = 12*z^2 by unfold z; ring]
  push_cast
  change log 5 + (j:ℝ) * (10 * log z) ≤ _
  nlinarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) j),
    mul_le_mul_of_nonneg_right hj' hzp.le, hz]

private theorem early (hs : 0 < s) (hx : 0 ≤ x) (he : x+1 ≤ s)
    (h : 0 < η) (ha : η ≤ 1/100) (hm : 0 ≤ M) (hd : δ ≤ M/s) :
    √(η^5*M*δ/(x+1)) ≤ 2*η^2*M*(root s (x+1) - root s x) := by
  let a := √((x+1)/s)
  let b := √(x/s)
  have h1 : a ≤ 1 := sqrt_le_one.mpr ((div_le_one hs).mpr he)
  have h2 : b ≤ a := sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hs.le)
  have h3 : a^2 = (x+1)/s := sq_sqrt (by positivity)
  have h4 : b^2 = x/s := sq_sqrt (by positivity)
  have h5 : 1/s ≤ (a-b) * (2*a) := by
    rw [show 1/s = (x+1)/s - x/s by ring, ← h3, ← h4]
    nlinarith only [sq_nonneg (a-b)]
  rw [root, root, min_eq_right h1, min_eq_right (h2.trans h1)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < a)
  refine le_trans (b := η^2*M*(1/s)) ?_ (by
    linarith only [mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ η^2*M)])
  rw [← sqrt_sq (show 0 ≤ a by positivity), ← sqrt_mul' _ (sq_nonneg a)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [h3]
  rw [le_div_iff₀ hs] at hd
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ η*M),
    mul_le_mul_of_nonneg_right (by linarith : η ≤ 1) (sq_nonneg M)]

private theorem log_step (hs : 0 < s) (hx : 0 ≤ x) :
    1/(s+(x+1)) ≤ logs s (x+1) - logs s x := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < (s+x)/(s+(x+1)))
  rw [log_div (by positivity) (by positivity)] at h
  have he : (s+x)/(s+(x+1)) = 1 - 1/(s+(x+1)) := by field_simp; ring
  unfold logs
  rw [log_div (by positivity) hs.ne', log_div (by positivity) hs.ne']
  rw [he] at h
  linarith

private theorem split_step (hs : 0 < s) (hx : 0 ≤ x)
    (h : 0 < η) (ha : η ≤ 1/100) (hm : 0 ≤ M) (hd : δ ≤ M/s) (hn : 0 ≤ δ) :
    √(η^5*M*δ/(x+1)) ≤ 2*η^2*M*(root s (x+1) - root s x) +
      √δ * √(2*η^5*M*(logs s (x+1) - logs s x)) := by
  rcases le_total (x+1) s with he|he
  · exact (early hs hx he h ha hm hd).trans (le_add_of_nonneg_right (by positivity))
  have hr : 0 ≤ root s (x+1) - root s x :=
    sub_nonneg.mpr (min_le_min le_rfl
      (sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hs.le)))
  have hl : 1/(x+1) ≤ 2*(logs s (x+1) - logs s x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_step hs hx) (by norm_num))
    rw [← mul_div_assoc]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  refine (le_add_of_nonneg_left (by positivity : 0 ≤ 2*η^2*M*(root s (x+1) - root s x))).trans' ?_
  rw [← sqrt_mul hn]
  apply sqrt_le_sqrt
  rw [show η^5*M*δ/(x+1) = η^5*M*δ*(1/(x+1)) by ring]
  linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ η^5*M*δ)]


/-- The early part uses the cap on each increment, while Cauchy–Schwarz
charges the late part to the total increment and the harmonic sum. -/
theorem sampling_bound {H : ℕ} {d : ℕ → ℝ}
    (h : 0 < η) (ha : η ≤ 1/100) (hm : 0 ≤ M)
    (hA : 0 < A) (hlog : log (1+4*A) ≤ 12/η^2)
    (hn : ∀ i, 0 ≤ d i) (hd : ∀ i, d i ≤ 4*A*M / H)
    (ht : ∑ i ∈ range H, d i ≤ 2*M) :
    (∑ i ∈ range H, √(η^5*M*d i/((i:ℝ)+1))) ≤ η*M := by
  by_cases hh : H = 0
  · rw [hh, range_zero, sum_empty]; positivity
  let s := (H:ℝ)/(4*A)
  have hs : 0 < s := by positivity
  let g := fun i : ℕ => 2*η^5*M*(logs s (i+1:ℕ) - logs s i)
  have hg (i : ℕ) : 0 ≤ g i := by
    unfold g
    rw [Nat.cast_succ]
    exact mul_nonneg (by positivity) ((by positivity : 0 ≤ 1/(s+(i+1))).trans
      (log_step hs (Nat.cast_nonneg i)))
  have hstep (i : ℕ) : √(η^5*M*d i/((i:ℝ)+1)) ≤
      2*η^2*M*(root s (i+1:ℕ) - root s i) + √(d i) * √(g i) := by
    have hdi : d i ≤ M/s := (hd i).trans_eq (by unfold s; field_simp)
    simpa only [g, Nat.cast_succ] using split_step hs (Nat.cast_nonneg i) h ha hm hdi (hn i)
  refine (sum_le_sum (fun i _ => hstep i)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_range_sub (fun i : ℕ => root s i)]
  refine (add_le_add le_rfl (sum_sqrt_mul_sqrt_le (range H) hn hg)).trans ?_
  have he : logs s H ≤ 12/η^2 := by
    have eq : (s+H)/s = 1+4*A := by unfold s; field_simp
    rw [logs, eq]; exact hlog
  have hsum : ∑ i ∈ range H, g i ≤ 24*η^3*M := by
    unfold g
    rw [← mul_sum, sum_range_sub (fun i : ℕ => logs s i)]
    have hz : logs s (↑(0:ℕ)) = 0 := by simp [logs, hs.ne']
    rw [hz, sub_zero]
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*η^5*M)).trans_eq
      (by field_simp; ring)
  have hb : √(∑ i ∈ range H, d i) * √(∑ i ∈ range H, g i) ≤ (3/4)*η*M := by
    have hp := sum_nonneg (s := range H) fun i _ => hn i
    rw [← sqrt_mul hp]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (mul_le_mul ht hsum (sum_nonneg fun i _ => hg i) (by positivity)).trans ?_⟩
    linarith only [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ η^2*M^2),
      show 0 ≤ η^2*M^2 by positivity]
  have hr : root s (↑(0:ℕ)) = 0 := by simp [root]
  rw [hr, sub_zero]
  have hr' : root s H ≤ 1 := min_le_left _ _
  linarith only [hb, mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ 2*η^2*M),
    mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ η*M), mul_nonneg h.le hm]

end Sampling

theorem online_le_max (I : Instance n) : online I ≤ prophet I := by
  simpa only [General.online_embed, General.prophet_embed] using
    Flags.online_le_prophet (General.embed I)

theorem max_nonneg (I : Instance n) : 0 ≤ prophet I :=
  (online_nonneg _).trans (online_le_max I)

/-- Bound the maximum by the online value plus the sum of all excesses. -/
theorem max_le_twice (I : Instance n) : prophet I ≤ 2 * online I := by
  let o := online I
  let f := fun v : ℝ => max v o - o
  have hn (v : ℝ) : 0 ≤ f v := sub_nonneg.mpr (le_max_right _ _)
  have h1 : joint I (fun _ => o) = o := by
    have h := joint_one I
    simp only [joint, mul_one] at h
    rw [joint, ← sum_mul, h, one_mul]
  have h2 : joint I (fun x => ∑ i, f (x i)) = ∑ i, gain (I i) o := by
    have he (i) : joint I (fun x => f (x i)) = gain (I i) o := joint_coord I i f
    simp_rw [← he]
    unfold joint
    simp only [mul_sum]
    rw [sum_comm]
  have h : prophet I ≤ joint I (fun x => o + ∑ i, f (x i)) := by
    apply joint_mono
    intro x _
    unfold best
    split
    · apply sup'_le
      intro i hi
      have hl := single_le_sum (f := fun i => f (x i)) (fun _ _ => hn _) hi
      exact le_trans (by unfold f; linarith [le_max_left (x i) o] : x i ≤ o + f (x i))
        (add_le_add le_rfl hl)
    · exact add_nonneg (online_nonneg I) (sum_nonneg fun _ _ => hn _)
  have he : joint I (fun x => o + ∑ i, f (x i)) =
      joint I (fun _ => o) + joint I (fun x => ∑ i, f (x i)) := by
    simp only [joint, mul_add, sum_add_distrib]
  rw [he, h1, h2] at h
  exact h.trans ((add_le_add le_rfl (total_gain I)).trans_eq (two_mul _).symm)

theorem sampling_error (m : Online.Market n) (h : 0 < η) (he : η ≤ 1/100)
    {j : ℕ} (hj : j ≤ levels η) (hy : Scan.count m.I m.q ≤ cap η j) :
    m.total (η^5*prophet m.I) m.L.card ≤ η*prophet m.I := by
  have ha := cap_ge h he j
  have hc := Scan.gain_cap m.I m.hq ha hy
  have ho := online_le_max m.I
  have hc' := hc.trans (mul_le_mul_of_nonneg_left ho (by linarith : 0 ≤ 4*cap η j))
  exact sampling_bound h he (max_nonneg _) (by linarith : 0 < cap η j)
    (cap_log h he hj) m.delta_nn
    (fun i => (m.delta_cap i).trans (div_le_div_of_nonneg_right hc' (by positivity)))
    (m.delta_sum.trans (by linarith))

section Grid

variable {j : ℕ} {q : ℝ}

def designated (I : Instance n) (η q : ℝ) :=
  univ.filter fun i => η^5*prophet I < gain (I i) q

def Success (I : Instance n) (η : ℝ) (j : ℕ) : Prop :=
  let q := price η (prophet I) j
  j ≤ levels η ∧ Scan.count I q ≤ cap η j ∧
    (q = 0 ∨ base η * cap η j < Scan.count I (q - η*prophet I))

theorem price_mem (h : 0 < η) (hm : 0 ≤ M) (j : ℕ) :
    price η M j ∈ Set.Icc (0:ℝ) ((4+η)*M) := by
  have hJ : (levels η : ℝ) ≤ 4/η+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hu := (Nat.cast_le (α := ℝ) |>.mpr (Nat.sub_le (levels η) j)).trans hJ
  exact ⟨by unfold price; positivity, (mul_le_mul_of_nonneg_right hu
    (mul_nonneg h.le hm)).trans_eq (by field_simp)⟩

private theorem price_step (hj : j+1 ≤ levels η) :
    price η M (j+1) = price η M j - η*M := by
  unfold price
  rw [Nat.cast_sub hj, Nat.cast_sub (show j ≤ levels η by omega), Nat.cast_succ]
  ring

/-- A failed test supplies the tail bound at the next price. The last
price is zero, so the descending scan cannot run past the grid. -/
theorem scan_success (h : 0 < η) (hm : 0 < prophet I) : ∃ j, Success I η j := by
  have ho : 0 < online I := by linarith [max_le_twice I]
  have hq : 4*online I ≤ price η (prophet I) 0 := by
    have ht := (div_le_iff₀ h).mp (Nat.le_ceil (4/η))
    rw [price, Nat.sub_zero, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (online_le_max I) (by norm_num : (0:ℝ) ≤ 4)).trans
      (mul_le_mul_of_nonneg_right ht hm.le)
  by_contra hf
  have goes (j : ℕ) (hj : j ≤ levels η) :
      Scan.count I (price η (prophet I) j) ≤ cap η j := by
    induction j with
    | zero =>
      simp only [cap, pow_zero]
      exact (sum_le_sum fun i _ => Flags.tail_anti (I i) hq).trans (Scan.start I ho)
    | succ j ih =>
      have hy := ih (by omega)
      rw [price_step hj, show cap η (j+1) = base η * cap η j from pow_succ' _ _]
      exact le_of_not_gt fun hbad => hf ⟨j, show j ≤ levels η by omega, hy, .inr hbad⟩
  exact hf ⟨levels η, le_rfl, goes _ le_rfl, .inl (by simp [price])⟩

theorem designated_small (h : 0 < η) (he : η ≤ 1/100) (hm : 0 < prophet I)
    (hq : 0 ≤ q) (hy : Scan.count I q ≤ cap η j) :
    ((designated I η q).card : ℝ) ≤ 4*cap η j/η^5 := by
  have hc := cap_ge h he j
  have hv := (Scan.gain_cap I hq hc hy).trans (mul_le_mul_of_nonneg_left
    (online_le_max I) (by linarith : 0 ≤ 4*cap η j))
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ hm
  rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum fun i hi => (mem_filter.mp hi).2.le).trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun i _ _ => (gain_mem (I i) hq).1).trans hv

theorem flag_bound (h : 0 < η) (he : η ≤ 1/100) (hm : 0 < prophet I)
    (hs : Success I η j) :
    ((designated I η (price η (prophet I) j)).card : ℝ) ≤
      4 * (1/η)^(5 + 10*levels η) := by
  have hu := designated_small h he hm (price_mem h hm.le j).1 hs.2.1
  have hc : cap η j ≤ cap η (levels η) :=
    pow_le_pow_right₀ (one_le_pow₀ (by linarith [large_inv h he])) hs.1
  exact hu.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 4)) (by positivity : 0 ≤ η^5)).trans_eq
      (by rw [pow_add, pow_mul, cap, base, div_pow, one_pow]; ring))

end Grid

section Suffix

variable {q r : ℝ}

/-- The union includes listed points with mass zero. -/
def supports (I : Instance n) := univ.biUnion fun i => (I i).support

/-- Inserting q before taking the minimum caps the threshold and supplies
the default when the strict upper set is empty. -/
def suffixPrice (I : Instance n) (q r : ℝ) :=
  (insert q ((supports I).filter (r < ·))).min' (insert_nonempty ..)

theorem suffixPrice_mem (I : Instance n) (hr : r < q) :
    suffixPrice I q r ∈ Set.Ioc r q := by
  have hh : suffixPrice I q r ∈ insert q ((supports I).filter (r < ·)) :=
    min'_mem _ _
  refine ⟨?_, min'_le _ q (mem_insert_self ..)⟩
  exact (mem_insert.mp hh).elim (fun e => e.symm ▸ hr) (fun h => (mem_filter.mp h).2)

/-- The weak threshold used in Market.rule implements the strict suffix
test on every listed mark, including ties at the original cutoff. -/
theorem suffix_iff {v : ℝ} (hr : r < q) (hv : v ∈ supports I) :
    suffixPrice I q r ≤ v ↔ r < v := by
  refine ⟨fun h => (suffixPrice_mem I hr).1.trans_le h, fun h => ?_⟩
  exact min'_le _ v (mem_insert_of_mem (mem_filter.mpr ⟨hv,h⟩))

theorem suffix_hits (I : Instance n) (hr : r < q) :
    Scan.hits I (suffixPrice I q r) = Scan.count I r := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun v hv => ?_
  have hs : v ∈ supports I := mem_biUnion.mpr ⟨i,mem_univ _,hv⟩
  simp only [suffix_iff hr hs]

theorem suffix_rule {k : ℕ} (m : Online.Market n) {K : Finset (Fin n)} (hk : K.card ≤ k)
    {b : ℕ} {a : History n} (ha : n-a.length ≤ b) {i : Fin n} {v : ℝ}
    (hv : v ∈ (m.I i).support) (hr : r < m.q) :
    (m.rule K hk b (suffixPrice m.I m.q r)).policy a i v = decide (r < v) := by
  have hs : v ∈ supports m.I := mem_biUnion.mpr ⟨i,mem_univ _,hv⟩
  simp only [Rule.policy, rule, ite_eq_left ha, suffix_iff hr hs]

end Suffix

/-- One step after any ordered prefix, conditioned only on the final b
identities being light. An arbitrary function of the next identity tests
the law. When R is empty the light sum vanishes and b is zero. At b = |R|
with R nonempty the light child has zero weight. -/
theorem conditional_prefix {C R : Finset (Fin n)} (hd : Disjoint C R)
    {b : ℕ} (hb : b < (C ∪ R).card) (hr : b ≤ R.card) (f : Fin n → ℝ) :
    let k := (C ∪ R).card
    let u := R.card
    ((∑ i ∈ C, weight (k-1) u b * f i) + (∑ i ∈ R, weight (k-1) (u-1) b * f i)) /
        k / weight k u b =
      ((∑ i ∈ C, f i) + ((u-b : ℕ):ℝ) * ((∑ i ∈ R, f i) / u)) / ((k-b : ℕ):ℝ) := by
  intro k u
  have hk : k = C.card + u := card_union_of_disjoint hd
  have hp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hw : 0 < weight k u b := by
    exact div_pos (by exact_mod_cast Nat.choose_pos hr) (by exact_mod_cast Nat.choose_pos hb.le)
  have ha : 0 < ((k-b : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < k-b)
  have hz : u = 0 → ∑ i ∈ R, f i = 0 := fun h => by rw [card_eq_zero.mp h, sum_empty]
  have hu := weight_light (k-1) u b _ hz
  have he : (k:ℝ)*weight k u b = weight (k-1) u b * ((k-b : ℕ):ℝ) := weight_drop hb u
  rw [← mul_sum, ← mul_sum, ← hu, div_eq_iff hw.ne', div_eq_iff hp.ne',
    ← mul_div_right_comm, ← mul_div_right_comm, eq_div_iff ha.ne']
  linear_combination -((∑ i ∈ C, f i) + ((u-b : ℕ):ℝ) * ((∑ i ∈ R, f i) / u)) * he

section Reserve

def share (η A : ℝ) := η^7 / A
def reserveSize (n : ℕ) (η A q : ℝ) := if q = 0 then 0 else ⌈share η A * n⌉₊
def cutoff (I : Instance n) (η q : ℝ) :=
  if q = 0 then 0 else suffixPrice I q (q - η * prophet I)

private theorem share_small (h : 0 < η) (he : η ≤ 1/100) (ha : 1 ≤ A) :
    4*share η A ≤ η/100 := by
  have hd : share η A ≤ η^7 := div_le_self (by positivity) ha
  have hp := pow_le_pow_of_le_one h.le (by linarith : η ≤ 1) (by decide : 3 ≤ 7)
  have h2 := pow_le_pow_left₀ h.le he 2
  linarith only [hd, hp, h, mul_le_mul_of_nonneg_left h2 h.le]

/-- Bounds for the actual rounded suffix length, when the scan stops at
a positive price. Both the conditioning weight and miss term refer to
the unconditional distribution of the suffix. -/
theorem reserve_estimate {H s : ℕ} {y : ℝ} (hc : H+s = n)
    (h : 0 < η) (he : η ≤ 1/100) (ha : 1 ≤ A)
    (hs : (s:ℝ) ≤ 4*A/η^5) (hy : base η*A < y) (hy' : y ≤ n) :
    let b := ⌈share η A * n⌉₊
    b ≤ H ∧ (b:ℝ) ≤ η/100*H ∧ 1-η ≤ weight n H b ∧ 1/(1+b*(y/n)) ≤ η := by
  have hap : 0 < A := by linarith
  let d := share η A
  have hd : 0 < d := by unfold d share; positivity
  have hy0 : 0 ≤ y := le_trans (by unfold base; positivity) hy.le
  have h1 : 1/η ≤ d*y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hy.le hd.le)
    have hpow := pow_le_pow_right₀ (by linarith [large_inv h he] : 1 ≤ 1/η)
      (by decide : 1 ≤ 3)
    rw [pow_one] at hpow
    exact hpow.trans_eq (by unfold d share base; field_simp)
  have h2 : 1 ≤ d*n :=
    (by linarith [large_inv h he] : 1 ≤ 1/η).trans
      (h1.trans (mul_le_mul_of_nonneg_left hy' hd.le))
  have hn : (0:ℝ) < n := lt_of_not_ge fun hn =>
    (by linarith only [h2, mul_nonpos_of_nonneg_of_nonpos hd.le hn])
  have h3 : d*s ≤ 4*η^2 :=
    (mul_le_mul_of_nonneg_left hs hd.le).trans_eq (by unfold d share; field_simp)
  have h4 : 8*η^2 ≤ η := by nlinarith
  have hcard : (H:ℝ)+s = n := by exact_mod_cast hc
  have hH : (n:ℝ) ≤ 2*H := by
    have hh : (2:ℝ)*s ≤ n := by
      apply le_of_mul_le_mul_left _ hd
      linarith only [h2,h3,h4,he]
    linarith
  let b := ⌈d*n⌉₊
  have hb : (b:ℝ) ≤ 2*d*n := by
    linarith only [h2,show (b:ℝ) < d*n+1 from Nat.ceil_lt_add_one (by positivity)]
  have hb' : (b:ℝ) ≤ η/100*H := by
    have hh : 4*d ≤ η/100 := share_small h he ha
    linarith only [hb,mul_le_mul_of_nonneg_left hH hd.le,
      mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) H)]
  have hbH : b ≤ H := by
    exact_mod_cast hb'.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith : η/100 ≤ 1))
  refine ⟨hbH, hb', ?_, ?_⟩
  · refine le_trans ?_ (weight_lower (by omega : H ≤ n) (by omega : b ≤ n))
    rw [show n-H = s by omega]
    apply sub_le_sub_left
    rw [div_le_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) s),
      mul_le_mul_of_nonneg_right h3 hn.le, mul_le_mul_of_nonneg_right h4 hn.le]
  · have hl : 1/η ≤ b*(y/n) := by
      refine h1.trans ((le_of_eq ?_).trans
        (mul_le_mul_of_nonneg_right (Nat.le_ceil (d*n)) (div_nonneg hy0 hn.le)))
      field_simp
    rw [div_le_iff₀ h] at hl
    change 1/(1+b*(y/n)) ≤ η
    rw [div_le_iff₀ (by positivity)]
    linarith only [hl,h]

theorem price_step_lower (h : 0 < η) (hm : 0 < M) (j : ℕ) :
    price η M j = 0 ∨ η*M ≤ price η M j := by
  unfold price
  by_cases h0 : levels η - j = 0
  · simp [h0]
  · exact .inr (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast (by omega : 1 ≤ levels η - j)))

theorem suffix_bounds (m : Online.Market n) (h : 0 < η) (he : η ≤ 1/100)
    (hm : 0 < prophet m.I) (ha : 1 ≤ A) (hq : m.q ≤ (4+η)*prophet m.I)
    (hstep : m.q = 0 ∨ η*prophet m.I ≤ m.q)
    {K : Finset (Fin n)} (hK : m.L = univ \ K) (hs : (K.card:ℝ) ≤ 4*A/η^5)
    (hy : m.q = 0 ∨ base η*A < Scan.count m.I (m.q - η*prophet m.I)) :
    let b := reserveSize n η A m.q
    let t := cutoff m.I η m.q
    b ≤ m.L.card ∧ (b:ℝ) ≤ η/100*m.L.card ∧ 1-η ≤ weight n m.L.card b ∧
      t ∈ Set.Icc 0 m.q ∧ m.allowance b t univ ≤ 6*η*prophet m.I := by
  have hc : m.L.card + K.card = n := by
    rw [hK,card_sdiff_add_card_eq_card (subset_univ K)]; simp
  by_cases hz : m.q = 0
  · simp only [cutoff, reserveSize, ite_eq_left hz]
    refine ⟨Nat.zero_le _, by simp; positivity, by simp [weight, h.le], ⟨le_rfl,m.hq⟩, ?_⟩
    simp [allowance, hz, Sample.const (Nat.zero_le _)]
    positivity
  have hgap : m.q - η*prophet m.I < m.q := sub_lt_self _ (mul_pos h hm)
  have hlo := hy.resolve_left hz
  have hh := sub_nonneg.mpr (hstep.resolve_left hz)
  let t := suffixPrice m.I m.q (m.q - η*prophet m.I)
  have hp : t ∈ Set.Ioc (m.q - η*prophet m.I) m.q := suffixPrice_mem _ hgap
  have ht : t ∈ Set.Icc 0 m.q := ⟨hh.trans hp.1.le, hp.2⟩
  rw [← suffix_hits m.I hgap] at hlo
  obtain ⟨hb,hb',hw,hmiss⟩ := reserve_estimate hc h he ha hs hlo (Scan.hits_le m.I _)
  let b := ⌈share η A * n⌉₊
  simp only [cutoff, reserveSize, ite_eq_right hz]
  refine ⟨hb, hb', hw, ht, ?_⟩
  have hu : b ≤ (univ : Finset (Fin n)).card := by simp; omega
  have hf := Sample.miss hu (fun i => qual (m.I i) t) (fun i _ => qual_mem _ _)
  rw [card_univ, Fintype.card_fin] at hf
  have hf' : Sample.avg univ b (m.failure t) ≤ η := hf.trans hmiss
  change m.allowance b t univ ≤ _
  rw [allowance, Sample.add, Sample.const hu, Sample.mul]
  have h5 : t ≤ 5 * prophet m.I :=
    ht.2.trans (hq.trans (mul_le_mul_of_nonneg_right (by linarith) hm.le))
  linarith only [hp.1, mul_le_mul_of_nonneg_left hf' ht.1, mul_le_mul_of_nonneg_right h5 h.le]

end Reserve

section Payoff

private theorem T_bound (L : Law) {v z o : ℝ} (hv : v ≤ z) (hz : o ≤ z) :
    T L v ≤ z + gain L o :=
  (T_mono L hv).trans (by rw [T_eq]; exact add_le_add le_rfl (ganti L hz))

/-- Every remaining designated gain and every mixture slot is charged at
the full-information value. The latter occurs only in this estimate. -/
private theorem table_upper (m : Online.Market n) (C : Finset (Fin n)) (l : ℕ) :
    m.W C l ≤ m.q + online m.I + (∑ i ∈ C, gain (m.I i) (online m.I)) +
      l * gain m.Q (online m.I) := by
  let o := online m.I
  have ho := online_nonneg m.I
  have hg (i) := (gain_mem (m.I i) ho).1
  have hm := (gain_mem m.Q ho).1
  have hq := m.hq
  have hl (A : Finset (Fin n)) (a : ℕ) :
      o ≤ m.q + o + (∑ i ∈ A, gain (m.I i) o) + a * gain m.Q o :=
    le_trans (le_add_of_nonneg_left hq) (le_trans (le_add_of_nonneg_right
      (sum_nonneg fun i _ => hg i)) (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg a) hm)))
  induction C using Finset.strongInductionOn generalizing l with
  | _ C ih =>
    induction l with
    | zero =>
      by_cases hc : C = ∅
      · subst C
        simpa using ho
      apply le_of_mul_le_mul_left _
        (by simpa using card_pos.mpr (nonempty_iff_ne_empty.mpr hc) : 0 < (C.card:ℝ)+(0:ℕ))
      rw [row]
      simp only [Nat.cast_zero, zero_mul, add_zero, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun i hi => ?_
      have h := T_bound (m.I i) (ih _ (erase_ssubset hi) 0) (hl _ _)
      rw [← add_sum_erase C (fun j => gain (m.I j) (online m.I)) hi]
      rw [Nat.cast_zero, zero_mul, add_zero] at h
      unfold o at h
      linarith only [h]
    | succ l il =>
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (C.card:ℝ) + (l+1:ℕ))
      rw [row, add_mul]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
      · rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun i hi => ?_
        have h := T_bound (m.I i) (ih _ (erase_ssubset hi) (l+1)) (hl _ _)
        rw [← add_sum_erase C (fun j => gain (m.I j) (online m.I)) hi]
        unfold o at h
        linarith only [h]
      · have h := T_bound m.Q il (hl _ _)
        rw [Nat.succ_sub_one, Nat.cast_succ]
        unfold o at h
        linarith only [h]

theorem root_upper (m : Online.Market n) {K : Finset (Fin n)} (hK : m.L = univ \ K) :
    m.W K m.L.card ≤ m.q + 2*prophet m.I := by
  have ho := online_nonneg m.I
  have hL : m.L.card * gain m.Q (online m.I) ≤ ∑ i ∈ m.L, gain (m.I i) (online m.I) := by
    rw [Q_gain _ _ ho]
    by_cases hh : m.L.card = 0
    · simp [card_eq_zero.mp hh]
    exact (mul_div_cancel₀ _ (by positivity : (m.L.card:ℝ) ≠ 0)).le
  have hs := sum_sdiff (f := fun i => gain (m.I i) (online m.I)) (subset_univ K)
  rw [← hK] at hs
  linarith only [table_upper m K m.L.card, hs, hL, total_gain m.I, online_le_max m.I]

private theorem shorten (m : Online.Market n) (K : Finset (Fin n)) (h : 0 < η)
    {b H : ℕ} (hb : b ≤ H) (hb' : (b:ℝ) ≤ η/100*H) :
    (1-η/100)*m.W K H ≤ m.W K (H-b) := by
  by_cases hz : H = 0
  · rw [hz,Nat.zero_sub]
    exact mul_le_of_le_one_left (m.nn _ _) (by linarith)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (H:ℝ))
  have hd := m.deletion K (Nat.sub_le H b)
  rw [Nat.cast_sub hb] at hd
  linarith only [hd,mul_le_mul_of_nonneg_right hb' (m.nn K H)]

private theorem payoff_core (m : Online.Market n) {K : Finset (Fin n)}
    (hK : m.L = univ \ K) (h : 0 < η) (he : η ≤ 1/100)
    (hq : m.q ≤ (4+η)*prophet m.I)
    (ha : ∀ i ∈ m.L, gain (m.I i) m.q ≤ η^5*prophet m.I)
    (ht : m.total (η^5*prophet m.I) m.L.card ≤ η*prophet m.I)
    {b : ℕ} {t : ℝ} (hb : b ≤ m.L.card) (hb' : (b:ℝ) ≤ η/100*m.L.card)
    (hw : 1-η ≤ weight n m.L.card b) (hp : t ∈ Set.Icc 0 m.q)
    (hc : m.allowance b t univ ≤ 6*η*prophet m.I) :
    let w := m.W K m.L.card
    w-14*η*prophet m.I ≤ reward m.I (m.rule K le_rfl b t).policy ∧
      online m.I ≤ w+η*prophet m.I := by
  intro w
  have hm := max_nonneg m.I
  have hτ : 0 ≤ η^5*prophet m.I := by positivity
  constructor
  · let H := m.L.card
    let z := weight n H b
    have h1 : z ≤ 1 := (weight_mem (card_le_univ m.L |>.trans_eq (Fintype.card_fin n))).2
    have h0 : 0 ≤ z := (weight_mem (card_le_univ m.L |>.trans_eq (Fintype.card_fin n))).1
    have hf := (abs_le.mp ((m.compare hτ ha false K (Nat.sub_le H b)).trans ht)).1
    have hl := shorten m K h hb hb'
    have hmul : (1-η)*(1-η/100)*w ≤ z*m.W K (H-b) := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 1-η)).trans
        (mul_le_mul_of_nonneg_right hw (m.nn _ _))
    have hu : w ≤ 601/100 * prophet m.I := by
      unfold w
      linarith only [root_upper m hK, hq, mul_le_mul_of_nonneg_right he hm]
    have low : w - 8*η*prophet m.I ≤ z*m.F false K (H-b) m.L := by
      linarith only [hmul, mul_le_mul_of_nonneg_left hf h0,
        mul_le_mul_of_nonneg_right h1 (mul_nonneg h.le hm),
        mul_le_mul_of_nonneg_left hu h.le, mul_nonneg h.le hm,
        mul_nonneg (sq_nonneg η) (show 0 ≤ w from m.nn _ _)]
    have hu' : b ≤ (univ : Finset (Fin n)).card :=
      hb.trans (card_le_card (subset_univ _))
    have hr := m.realized (K := K) le_rfl b t hp univ [] (by simp) rfl hu'
    rw [funded, card_univ, Fintype.card_fin, ← hK, inter_univ] at hr
    change z*m.F false K (H-b) m.L ≤
      reward m.I (m.rule K le_rfl b t).policy + m.allowance b t univ at hr
    linarith only [low,hr,hc]
  · have hd : Disjoint K m.L := by
      rw [hK]
      exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
    have hu : K ∪ m.L = univ := by rw [hK]; ext; simp
    have h₁ := m.upper K m.L hd
    rw [hu,bestOf,card_univ,Fintype.card_fin] at h₁
    have h₂ := (abs_le.mp ((m.compare hτ ha true K le_rfl).trans ht)).2
    unfold w online
    linarith only [h₁,h₂]

/-- The market of a particular grid index. No choice of a good index or
optimal rule occurs here. -/
def gridMarket (I : Instance n) (η : ℝ) (j : ℕ) (h : 0 < η) : Online.Market n :=
  let q := price η (prophet I) j
  ⟨I, univ \ designated I η q, q, (price_mem h (max_nonneg I) j).1⟩

/-- The table, rule and unclipped bracket at any successful scan index.
Both the comparison rule and the true optimum are for the same instance. -/
theorem computed_payoff {ε : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) 1)
    (hm : 0 < prophet I) {j : ℕ} (hs : Success I (ε/100) j) :
    let η := ε/100
    let M := prophet I
    let m := gridMarket I η j (div_pos he.1 (by norm_num))
    let K := designated I η m.q
    let b := reserveSize n η (cap η j) m.q
    let t := cutoff I η m.q
    let w := m.W K m.L.card
    let opt := General.online (General.embed I)
    (1-ε)*opt ≤ w-14*η*M ∧
      w-14*η*M ≤ General.reward (General.embed I) (m.rule K le_rfl b t).policy ∧
      opt ≤ w+η*M ∧ (w+η*M)-(w-14*η*M) ≤ ε*opt := by
  intro η M m K b t w opt
  have h : 0 < η := div_pos he.1 (by norm_num)
  have h' : η ≤ 1/100 := div_le_div_of_nonneg_right he.2.le (by norm_num)
  have hk : m.L = univ \ K := rfl
  have hc := cap_ge h h' j
  have hy : Scan.count m.I m.q ≤ cap η j := hs.2.1
  have hf := designated_small h h' hm m.hq hy
  have hq : m.q ≤ (4+η)*M := (price_mem h hm.le j).2
  have ha (i) (hi : i ∈ m.L) : gain (m.I i) m.q ≤ η^5*prophet m.I := by
    rw [hk] at hi
    exact le_of_not_gt fun hg => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,hg⟩)
  obtain ⟨hb,hb',hw,hp,hcost⟩ := suffix_bounds m h h' hm hc hq
    (price_step_lower h hm j) hk hf hs.2.2
  obtain ⟨hl,hu⟩ := payoff_core m hk h h' hq ha (sampling_error m h h' hs.1 hy)
    hb hb' hw hp hcost
  have hle : opt ≤ w+η*M := by unfold opt; rw [General.online_embed]; exact hu
  have hwidth : (w+η*M)-(w-14*η*M) ≤ ε*opt := by
    have hm' : M ≤ 2*opt := by
      unfold opt; rw [General.online_embed]; exact max_le_twice I
    have hε : ε = 100*η := by unfold η; ring
    rw [hε]
    linarith only [mul_le_mul_of_nonneg_left hm' h.le, mul_pos h (show 0 < M from hm)]
  exact ⟨by linarith only [hle,hwidth], by rw [Six.reward_embed]; exact hl, hle, hwidth⟩

theorem zero_payoff {ε : ℝ} (hm : prophet I = 0) (π : Policy n) :
    let opt := General.online (General.embed I)
    (1-ε)*opt ≤ 0 ∧ 0 ≤ General.reward (General.embed I) π ∧ opt ≤ 0 ∧ 0 ≤ ε*opt := by
  have ho := le_antisymm ((online_le_max I).trans_eq hm) (online_nonneg I)
  simp only [General.online_embed, Six.reward_embed, ho, mul_zero, le_refl, true_and, and_true]
  exact nonneg_play _ _ _ _ _

end Payoff

end ProphetSeparation.EPTAS

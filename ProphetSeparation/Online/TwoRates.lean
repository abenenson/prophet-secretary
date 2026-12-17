module

public import ProphetSeparation.Online.Result
public import ProphetSeparation.WidthBarrier.Rates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bit budgets for a fixed number of laws

`one_law_bits` uses rank to infer the sole remaining count.
`fixed_law_bits_of_regret` combines a two-law obstruction with the uniform
counter bound. The second population absorbs all padding.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Online

open WidthBarrier Real

/-- For every even `m ≥ 2` and `N ≥ 901*m`, some instance on `m+N+1` labels
has exactly two laws, each assigning the mark zero a probability strictly
between zero and one, and has online value in `(0,1]`. Every timed controller
with `900*k ≤ m` and `log (S+1) ≤ ⌊log₂ m⌋/7200` loses at least `(1/(32000*m))²`
against this online value. -/
def TwoRegret : Prop :=
  ∀ {m N : ℕ}, 2 ≤ m → Even m → 901*m ≤ N →
    ∃ I : Instance (m+N+1), let J := General.embed I
    LawTypes 2 J ∧ ¬ LawTypes 1 J ∧
    (∀ i, 0 < J.law i {0} ∧ J.law i {0} < 1) ∧
    0 < General.online J ∧ General.online J ≤ 1 ∧
    ∀ k S : ℕ, 900*k ≤ m → log ((S:ℝ)+1) ≤ (Nat.log 2 m:ℝ)/7200 →
    ∀ C : Controller (m+N+1) k S,
      C.reward J none + (1/(32000*(m:ℝ)))^2 ≤ General.online J

/-- A bit budget suffices if each instance admits its own controller
with no designated labels and at most the prescribed relative error.
The lower bound allows the controller to read dates. -/
def sufficient (n r : ℕ) (ε : ℝ) (b : ℕ) : Prop :=
  ∀ I : Instance n, LawTypes r (General.embed I) →
    ∃ C : Controller n 0 (2^b), (1-ε)*General.online (General.embed I) ≤
      C.reward (General.embed I) none

/-- The upper bounds supply controllers that ignore current and recorded dates. -/
def sufficientDateFree (n r : ℕ) (ε : ℝ) (b : ℕ) : Prop :=
  ∀ I : Instance n, LawTypes r (General.embed I) →
    ∃ C : Controller n 0 (2^b), C.dateFree ∧
      (1-ε)*General.online (General.embed I) ≤ C.reward (General.embed I) none

variable {n r m d : ℕ} {ε T : ℝ}

theorem sufficientDateFree.sufficient (h : sufficientDateFree n r ε d) :
    sufficient n r ε d := by
  intro I hI
  obtain ⟨C,_,hc⟩ := h I hI
  exact ⟨C,hc⟩

private lemma exact_budget (n r : ℕ) (he : 0 ≤ ε) :
    sufficientDateFree n r ε ((r-1) * Nat.clog 2 (n+1)) := by
  intro I hI
  obtain ⟨C, hd, hc⟩ := exact_counts (General.embed I) hI
  exact ⟨C, hd, hc.symm ▸ mul_le_of_le_one_left (General.online_nonneg _) (sub_le_self _ he)⟩

/-- One law requires neither dates nor writable bits even for exact optimality. -/
theorem one_law_bits (n : ℕ) : sufficientDateFree n 1 0 0 := by
  simpa using exact_budget n 1 (le_refl (0:ℝ))

private lemma binary (hT : 2 ≤ T) : 1 ≤ logb 2 T := by
  simpa [logb_self_eq_one (by norm_num : (1:ℝ) < 2)] using
    logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 2) hT

-- Pay one extra factor of T for the zero count and one for rounding up the logarithm.
private lemma counter {k A : ℕ} (hT : 2 ≤ T) (hA : (A : ℝ) ≤ T^k) :
    (Nat.clog 2 (A+1) : ℝ) ≤ (k+2 : ℝ) * logb 2 T := by
  have ht : (1:ℝ) ≤ T := by linarith
  have e : ((↑(A+1 : ℕ)) : ℝ) ≤ T^(k+1) := by
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    nlinarith [one_le_pow₀ (n := k) ht]
  have h := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) e
  rw [logb_pow, Nat.cast_add k, Nat.cast_one] at h
  rw [← natCeil_logb_natCast]
  norm_num only [Nat.cast_ofNat]
  have u := Nat.ceil_lt_add_one (logb_nonneg (by norm_num : (1:ℝ) < 2)
    (show (1:ℝ) ≤ ↑(A+1 : ℕ) by simp))
  linarith [binary hT]

private def degree (r : ℕ) := 1 + 2 * (9 + 12*r)

private lemma flags_poly (r : ℕ) (he : 0 < ε) (ht : 100 ≤ 1/ε) :
    (flagLimit r ε : ℝ) ≤ (1/ε)^degree r := by
  let x := 1/(ε/100)
  have h : x = 100 * (1/ε) := by unfold x; ring
  have h1 : 1 ≤ x := by linarith
  have h2 : x ≤ (1/ε)^2 := by nlinarith
  unfold flagLimit
  refine (Nat.floor_le (by positivity)).trans ?_
  change 4 * x^9 * (x^12)^min r ⌈4/(ε/100)⌉₊ ≤ _
  rw [mul_assoc, ← pow_mul, ← pow_add, degree, pow_add (1/ε), pow_one, pow_mul (1/ε)]
  exact mul_le_mul (by linarith) ((pow_le_pow_right₀ h1
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_left _ _)) _)).trans
    (pow_le_pow_left₀ (by linarith) h2 _)) (by positivity) (by positivity)

private def factor (r : ℕ) : ℝ := r * ((degree r : ℝ) + 2)

private lemma upper_rate (r : ℕ) (he : 0 ≤ ε) (ht : 100 ≤ budgetScale n ε) :
    ∃ d : ℕ, (d:ℝ) ≤ factor r * logb 2 (budgetScale n ε) ∧ sufficientDateFree n r ε d := by
  have ht2 : 2 ≤ budgetScale n ε := by linarith
  by_cases h : budgetScale n ε = n
  · refine ⟨_, ?_, exact_budget n r he⟩
    have hn : (n : ℝ) ≤ budgetScale n ε ^ degree r := by
      rw [← h]
      exact le_self_pow₀ (by linarith) (by unfold degree; omega)
    rw [Nat.cast_mul, factor, mul_assoc]
    exact mul_le_mul (Nat.cast_le.mpr (Nat.sub_le _ _)) (counter ht2 hn)
      (by positivity) (by positivity)
  have he' : 0 < ε := he.lt_of_ne fun e ↦ h (by simp [budgetScale, ← e])
  have h' : budgetScale n ε = 1/ε := by
    simp only [budgetScale, ite_eq_right he'.ne'] at h ⊢
    exact min_eq_right (le_of_not_ge fun e ↦ h (min_eq_left e))
  rw [h'] at ht ht2 ⊢
  have he1 : ε < 1 := by
    have := (le_div_iff₀ he').mp ht
    linarith
  refine ⟨bitLimit n r ε, ?_,
    fun I hI ↦ (exists_controller_ge_of_lawTypes I hI ⟨he', he1⟩).2⟩
  refine (Nat.cast_le.mpr (min_le_right _ _)).trans ?_
  rw [Nat.cast_mul, factor, mul_assoc]
  exact mul_le_mul_of_nonneg_left (counter ht2 (flags_poly r he' ht)) (by positivity)

-- Round down to an even number of unit offers. The two inequalities retain
-- both the loss margin and the logarithmic size after rounding.
private lemma round_even (ht : 128000^2 ≤ T) :
    ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ (64000*(m:ℝ))^2 ≤ T ∧ T ≤ (128000*(m:ℝ))^2 := by
  have ht0 : 0 ≤ T := by linarith
  have h : 128000 ≤ √T := (Real.le_sqrt (by norm_num) ht0).mpr ht
  let j := ⌊√T / 128000⌋₊
  have hj : 1 ≤ j := Nat.le_floor (by push_cast; linarith)
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hu : (j:ℝ) ≤ √T / 128000 := Nat.floor_le (by positivity)
  have hl : √T / 128000 < (j:ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨2*j, by omega, even_two_mul _, ?_, ?_⟩
  · rw [← sq_sqrt ht0]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  · conv_lhs => rw [← sq_sqrt ht0]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith

private lemma fit (he : 0 ≤ ε) (hm : 2 ≤ m)
    (h : (64000*(m:ℝ))^2 ≤ budgetScale n ε) :
    902*m + 1 ≤ n ∧ ε < (1/(32000*(m:ℝ)))^2 := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (64000*(m:ℝ))^2 ≤ n := by
    unfold budgetScale at h
    split at h
    · exact h
    · exact h.trans (min_le_left _ _)
  constructor
  · have hn : 902*(m:ℝ)+1 ≤ n := by nlinarith
    exact_mod_cast hn
  have hp : (0:ℝ) < m := by linarith
  rcases he.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  simp only [budgetScale, ite_eq_right h0.ne'] at h
  have he' := (le_div_iff₀ h0).mp (h.trans (min_le_right _ _))
  rw [div_pow, one_pow, lt_div_iff₀ (by positivity)]
  linarith [mul_pos (sq_pos_of_pos hp) h0]

private lemma forced (h : TwoRegret) (hr : 2 ≤ r) (hm : 2 ≤ m) (hev : Even m)
    (he : 0 ≤ ε) (hn : 902*m+1 ≤ n) (hg : ε < (1/(32000*(m:ℝ)))^2)
    (hd : sufficient n r ε d) :
    (Nat.log 2 m:ℝ)/7200 < log (((2^d : ℕ):ℝ)+1) := by
  obtain ⟨N, hN, rfl⟩ : ∃ N, 901*m ≤ N ∧ n = m+N+1 := ⟨n-m-1, by omega, by omega⟩
  obtain ⟨I, hI⟩ := h hm hev hN
  obtain ⟨⟨c,hc⟩, _, _, _, hu, hreg⟩ := hI
  have hl : LawTypes r (General.embed I) :=
    ⟨fun i ↦ Fin.castLE hr (c i), fun i j e ↦ hc i j (Fin.castLE_injective hr e)⟩
  obtain ⟨C,hC⟩ := hd I hl
  by_contra! hs
  have hw := hreg 0 (2^d) (by simp) hs C
  linarith only [hg, hC, hw, mul_le_mul_of_nonneg_left hu he]

private lemma log_states (d : ℕ) : log (((2^d : ℕ):ℝ)+1) ≤ (d:ℝ)+1 := by
  push_cast
  have hp : (2:ℝ)^d + 1 ≤ 2^(d+1) := by
    rw [pow_succ]
    linarith [one_le_pow₀ (n := d) (by norm_num : (1:ℝ) ≤ 2)]
  refine (Real.log_le_log (by positivity) hp).trans ?_
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
  apply mul_le_of_le_one_right (by positivity)
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private lemma log_scale (ht : 0 < T) (hm : 2 ≤ m) (hu : T ≤ (128000*(m:ℝ))^2) :
    logb 2 T ≤ 2 * ((Nat.log 2 m:ℝ) + 18) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) ht hu
  rw [logb_pow, logb_mul (by norm_num) hm'.ne'] at hl
  have hc := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by norm_num : (0:ℝ) < 128000) (by norm_num : (128000:ℝ) ≤ 2^17)
  rw [logb_pow, logb_self_eq_one (by norm_num)] at hc
  have hf := Nat.lt_floor_add_one (logb (↑(2 : ℕ)) (m:ℝ))
  rw [natFloor_logb_natCast] at hf
  push_cast at hc hf hl
  linarith

/-- For each fixed law bound of at least two, the sufficient bit budgets have
logarithmic order in the common size and accuracy scale, including zero error. -/
theorem fixed_law_bits_of_regret (h : TwoRegret) {r : ℕ} (hr : 2 ≤ r) :
    ∃ a b T₀ : ℝ, 0 < a ∧ 0 < b ∧ 3 ≤ T₀ ∧ ∀ n : ℕ, ∀ ε : ℝ, 0 ≤ ε →
      T₀ ≤ budgetScale n ε →
      (∀ d : ℕ, sufficient n r ε d → a * logb 2 (budgetScale n ε) ≤ d) ∧
      ∃ d : ℕ, (d:ℝ) ≤ b * logb 2 (budgetScale n ε) ∧ sufficientDateFree n r ε d := by
  have hr' : 0 < r := by omega
  refine ⟨1/30000, factor r, max (128000^2) (2^(30000:ℝ)), by norm_num,
    by unfold factor; positivity, le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro n ε he ht
  obtain ⟨hsize,hlog⟩ := max_le_iff.mp ht
  refine ⟨?_, upper_rate r he (by linarith only [hsize])⟩
  intro d hd
  have ht0 : 0 < budgetScale n ε := by linarith only [hsize]
  have hl : 30000 ≤ logb 2 (budgetScale n ε) :=
    (le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) ht0).mpr hlog
  obtain ⟨m,hm,hev,hlo,hhi⟩ := round_even hsize
  obtain ⟨hn,hg⟩ := fit he hm hlo
  have hs := (forced h hr hm hev he hn hg hd).trans_le (log_states d)
  linarith only [hl, hs, log_scale ht0 hm hhi]

end ProphetSeparation.Online

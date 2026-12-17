module

public import ProphetSeparation.WidthBarrier.Rates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Choosing the population sizes

The floor is clamped at the hard family's minimum size, so the finite
obstruction holds for every accuracy. A separate threshold makes the clamp
inactive and gives the strict adaptive shortfall under comparison.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open Real
variable {n d : ℕ} {c ε : ℝ}

namespace HardParameters

variable (p : HardParameters)

/-- First size supporting the minimum special population. -/
def firstSize := 1 + (1 + p.Q)*p.m₀

/-- Continuous special population size before truncating and clamping. -/
def targetSize (n : ℕ) (ε : ℝ) : ℝ :=
  let u := ((n:ℝ)-1)/(1+p.Q)
  if ε = 0 then u else min u (p.c₀/(2*ε))

/-- Number of special labels used for the obstruction. -/
def special (n : ℕ) (ε : ℝ) := max p.m₀ ⌊p.targetSize n ε⌋₊

/-- Remaining labels after the sure and special offers. -/
def background (n : ℕ) (ε : ℝ) := n - 1 - p.special n ε

/-- Comparison factor between the continuous size and the common scale. -/
def fraction : ℝ := min (1/(2*(1+p.Q))) (p.c₀/2)

theorem fraction_pos : 0 < p.fraction := by
  have := p.gap.1
  unfold fraction
  positivity

private lemma firstSize_ge : 2 ≤ p.firstSize := by
  unfold firstSize
  nlinarith [p.minimum]

private lemma target_bounds (hn : 2 ≤ n) (he : 0 ≤ ε) :
    p.fraction * budgetScale n ε ≤ p.targetSize n ε ∧
      p.targetSize n ε ≤ budgetScale n ε := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hu : p.fraction * n ≤ ((n:ℝ)-1)/(1+p.Q) := by
    have h := mul_le_mul_of_nonneg_right
      (show p.fraction ≤ 1/(2*(1+p.Q)) from min_le_left _ _) (Nat.cast_nonneg (α := ℝ) n)
    refine h.trans ?_
    field_simp
    linarith
  have hv : ((n:ℝ)-1)/(1+p.Q) ≤ n := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) (n*p.Q)]
  rcases he.eq_or_lt with h | h
  · simpa [targetSize, budgetScale, ← h] using And.intro hu hv
  simp only [targetSize, budgetScale, ite_eq_right h.ne']
  have h1 : p.fraction * (1/ε) ≤ p.c₀/(2*ε) := by
    rw [← div_div, mul_one_div]
    exact div_le_div_of_nonneg_right (min_le_right _ _) he
  exact ⟨le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) p.fraction_pos.le).trans hu)
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) p.fraction_pos.le).trans h1),
    min_le_min hv (by field_simp; linarith [p.gap.2])⟩

private lemma special_pos : 0 < (p.special n ε : ℝ) := by
  have h : p.m₀ ≤ p.special n ε := le_max_left _ _
  exact_mod_cast lt_of_lt_of_le (by linarith [p.minimum]) h


private lemma scale_pos (hn : 2 ≤ n) (he : 0 ≤ ε) : 0 < budgetScale n ε := by
  have : 0 < n := by omega
  unfold budgetScale
  split
  · positivity
  next h => have := he.lt_of_ne (Ne.symm h); positivity

private lemma fit (hn : p.firstSize ≤ n) (he : 0 ≤ ε) :
    1 + (1+p.Q)*p.special n ε ≤ n := by
  have hn' := p.firstSize_ge.trans hn
  have hx := mul_pos p.fraction_pos (scale_pos hn' he)
  have h : (p.special n ε : ℝ) ≤ ((n:ℝ)-1)/(1+p.Q) := by
    rw [special, Nat.cast_max, max_le_iff]
    constructor
    · rw [le_div_iff₀ (by positivity)]
      unfold firstSize at hn
      have e : (1:ℝ) + (1+p.Q)*p.m₀ ≤ n := by exact_mod_cast hn
      linarith
    refine (Nat.floor_le (hx.trans_le (p.target_bounds hn' he).1).le).trans ?_
    unfold targetSize
    dsimp
    split
    · exact le_rfl
    exact min_le_left _ _
  rw [le_div_iff₀ (by positivity)] at h
  have : (1:ℝ) + (1+p.Q)*p.special n ε ≤ n := by linarith
  exact_mod_cast this

/-- The hard witness at the prescribed size, for every nonnegative error. -/
theorem fixed_size (H : p.HardFamily c) (hn : p.firstSize ≤ n) (he : 0 ≤ ε) :
    Obstruction c n (p.special n ε) (p.background n ε)
      (p.α*p.special n ε) ((p.special n ε:ℝ)^p.β) (p.c₀/p.special n ε) := by
  have hf := p.fit hn he
  rw [add_mul, one_mul] at hf
  have hN : p.Q*p.special n ε ≤ p.background n ε := by unfold background; omega
  have e : 1 + p.special n ε + p.background n ε = n := by unfold background; omega
  have h := H (p.special n ε) _ (le_max_left _ _) hN
  rwa [e] at h

/-- The threshold removes the clamp, giving both size bounds and a loss
strictly greater than the requested error, including error zero. -/
theorem floor_regime (hn : 2 ≤ n) (he : 0 ≤ ε)
    (ht : 2*p.m₀ / p.fraction ≤ budgetScale n ε) :
    p.special n ε = ⌊p.targetSize n ε⌋₊ ∧
      p.fraction/2 * budgetScale n ε ≤ p.special n ε ∧
      (p.special n ε:ℝ) ≤ budgetScale n ε ∧ ε < p.c₀/p.special n ε := by
  obtain ⟨hl,hu⟩ := p.target_bounds hn he
  rw [div_le_iff₀ p.fraction_pos] at ht
  have hm : (4:ℝ) ≤ p.m₀ := by exact_mod_cast p.minimum
  have hx : p.m₀ ≤ p.targetSize n ε := by linarith
  have heq : p.special n ε = ⌊p.targetSize n ε⌋₊ :=
    max_eq_right (Nat.le_floor hx)
  have hb : (p.special n ε : ℝ) ≤ p.targetSize n ε := by
    rw [heq]
    exact Nat.floor_le (by linarith)
  refine ⟨heq, ?_, hb.trans hu, ?_⟩
  · rw [heq]
    linarith [Nat.lt_floor_add_one (p.targetSize n ε)]
  have hpos : 0 < (p.special n ε:ℝ) := p.special_pos
  rcases he.eq_or_lt with h | h
  · exact h.symm.trans_lt (div_pos p.gap.1 hpos)
  have h' : (p.special n ε:ℝ) ≤ p.c₀/(2*ε) := by
    refine hb.trans ?_
    simp only [targetSize, ite_eq_right h.ne']
    exact min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h'
  rw [lt_div_iff₀ hpos]
  linarith [p.gap.1]


/-- Under comparison every allowed controller misses the adaptive target
strictly on the same finite instance. -/
theorem fixed_shortfall (H : p.HardFamily c) (Hcmp : c ≤ c_adaptive)
    (hn : p.firstSize ≤ n) (he : 0 ≤ ε) (ht : 2*p.m₀ / p.fraction ≤ budgetScale n ε) :
    ∃ (I : Instance n) (s : Fin n), 0 < prophet I ∧
      Populations (General.embed I) s (p.special n ε) (p.background n ε) ∧
      ∀ k S : ℕ, 0 < S → k ≤ p.α*p.special n ε → S ≤ (p.special n ε:ℝ)^p.β →
        ∀ C : Controller n k S,
          C.reward (General.embed I) (some s) / prophet I < c_adaptive - ε := by
  obtain ⟨I,s,hp,hpops,h⟩ := p.fixed_size H hn he
  have hg := (p.floor_regime (p.firstSize_ge.trans hn) he ht).2.2.2
  exact ⟨I,s,hp,hpops,fun k S hs hk hw C ↦
    (h k S hs hk hw C).trans_lt (by linarith)⟩

/-- Both the floor regime and the square-root comparison hold from this scale. -/
def cutoff : ℝ :=
  max 3 (max p.firstSize (max (2*p.m₀ / p.fraction) ((2/p.fraction)^2)))

private lemma large (he : 0 ≤ ε) (ht : p.cutoff ≤ budgetScale n ε) :
    p.firstSize ≤ n ∧ 2*p.m₀ / p.fraction ≤ budgetScale n ε ∧
    budgetScale n ε ^ (1/2:ℝ) ≤ (p.special n ε:ℝ) := by
  simp only [cutoff, max_le_iff] at ht
  obtain ⟨h3,h1,h2,h4⟩ := ht
  have hn : p.firstSize ≤ n := by
    have h : budgetScale n ε ≤ n := by
      unfold budgetScale
      split
      · exact le_rfl
      exact min_le_left _ _
    exact_mod_cast h1.trans h
  refine ⟨hn,h2,?_⟩
  have hr := (p.floor_regime (p.firstSize_ge.trans hn) he h2).2.1
  refine le_trans ?_ hr
  rw [← sqrt_eq_rpow]
  have h5 := sqrt_le_sqrt h4
  rw [sqrt_sq (by have := p.fraction_pos; positivity)] at h5
  rw [div_le_iff₀ p.fraction_pos] at h5
  have h6 := mul_le_mul_of_nonneg_right h5 (sqrt_nonneg (budgetScale n ε))
  nlinarith [congrArg (fun x ↦ p.fraction*x) (sq_sqrt (show 0 ≤ budgetScale n ε by linarith))]

private lemma scaled_budgets (he : 0 ≤ ε) (ht : p.cutoff ≤ budgetScale n ε) :
    (p.α * (p.fraction/2)) * budgetScale n ε ≤ p.α * p.special n ε ∧
      budgetScale n ε ^ (p.β/2) ≤ (p.special n ε:ℝ)^p.β := by
  obtain ⟨hn,hf,hr⟩ := p.large he ht
  have hs := p.firstSize_ge.trans hn
  constructor
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (p.floor_regime hs he hf).2.1 p.flags.1.le
  rw [show p.β/2 = 1/2*p.β by ring, rpow_mul (scale_pos hs he).le]
  exact rpow_le_rpow (rpow_nonneg (scale_pos hs he).le _) hr p.states.1.le

/-- Linear designation and polynomial state budgets on one instance at
each sufficiently large size, with an inverse-size gap. -/
theorem linear_gap (H : p.HardFamily c) (hn : ⌈p.cutoff⌉₊ ≤ n) :
    Obstruction c n (p.special n 0) (p.background n 0)
      (p.α * (p.fraction/2) * n) ((n:ℝ) ^ (p.β/2)) (p.c₀/n) := by
  have ht : p.cutoff ≤ budgetScale n 0 := by simpa [budgetScale] using (Nat.ceil_le.mp hn)
  obtain ⟨hs,hf,_⟩ := p.large le_rfl ht
  obtain ⟨hk,hw⟩ := p.scaled_budgets le_rfl ht
  have hsize := (p.floor_regime (p.firstSize_ge.trans hs) le_rfl hf).2.2.1
  simp only [budgetScale, ↓reduceIte] at hk hw hsize
  obtain ⟨I,s,hp,hpop,h⟩ := p.fixed_size H hs le_rfl
  refine ⟨I,s,hp,hpop,fun k S hS a b C ↦ (h k S hS (a.trans hk) (b.trans hw) C).trans ?_⟩
  exact sub_le_sub_left (div_le_div_of_nonneg_left p.gap.1.le p.special_pos hsize) _

theorem linear_gap_adaptive (H : p.HardFamily c) (Hcmp : c ≤ c_adaptive)
    (hn : ⌈p.cutoff⌉₊ ≤ n) :
    Obstruction c_adaptive n (p.special n 0) (p.background n 0)
      (p.α * (p.fraction/2) * n) ((n:ℝ) ^ (p.β/2)) (p.c₀/n) := by
  obtain ⟨I,s,hp,hpop,h⟩ := p.linear_gap H hn
  exact ⟨I,s,hp,hpop,fun k S hs a b C ↦ (h k S hs a b C).trans (sub_le_sub_right Hcmp _)⟩

/-- The minimum feasible flag and bit budgets on any class containing the
two-population witnesses satisfy simultaneous lower bounds. -/
theorem lower_budgets (H : p.HardFamily c) (Hcmp : c ≤ c_adaptive)
    (F : ClassAt n) (hF : ∀ I, TwoPopulations I → F I)
    (he : 0 ≤ ε) (ht : p.cutoff ≤ budgetScale n ε) :
    p.α * (p.fraction/2) * budgetScale n ε ≤ (flagBudgetMin F ε:ℝ) ∧
      p.β/2 * logb 2 (budgetScale n ε) ≤ (Bits F ε:ℝ) := by
  obtain ⟨hn,hf,_⟩ := p.large he ht
  have hn' : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) (p.firstSize_ge.trans hn)
  obtain ⟨I,s,hp,hpop,h⟩ := p.fixed_shortfall H Hcmp hn he hf
  have hI := hF (General.embed I) ⟨s,_,_,hpop⟩
  have hp' : 0 < General.prophet (General.embed I) := by rwa [General.prophet_embed]
  obtain ⟨hk,hw⟩ := p.scaled_budgets he ht
  have needed (k S : ℕ) (hS : 0 < S) (C : Controller n k S)
      (hu : (c_adaptive - ε) * General.prophet (General.embed I) ≤ C.reward (General.embed I) none)
      (ha : k ≤ p.α * p.special n ε) : (p.special n ε:ℝ)^p.β < S := by
    obtain ⟨D,hd⟩ := ignore_free C (some s)
    rw [General.prophet_embed, ← hd] at hu
    exact lt_of_not_ge fun hb ↦ (h k S hS ha hb D).not_ge ((le_div_iff₀ hp).mpr hu)
  constructor
  · obtain ⟨C,_,hv⟩ := flags_attained F hn' he _ hI hp'
    refine hk.trans (le_of_not_gt fun a ↦ ?_)
    have hb := needed _ _ (by decide) C hv a.le
    have hm : 1 ≤ (p.special n ε:ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
        have : 0 < (p.special n ε:ℝ) := p.special_pos
        exact_mod_cast this.ne')
    exact hb.not_ge (by simpa using one_le_rpow hm p.states.1.le)
  obtain ⟨C,hv⟩ := bits_attained F hn' he _ hI hp'
  have ha := p.flags.1
  have hb := needed _ _ (by positivity) C hv (by simp; positivity)
  have hscale := scale_pos (p.firstSize_ge.trans hn) he
  have hg := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (rpow_pos_of_pos hscale _) (hw.trans hb.le)
  rw [logb_rpow_eq_mul_logb_of_pos hscale, Nat.cast_pow, Nat.cast_ofNat, logb_pow,
    logb_self_eq_one (by norm_num), mul_one] at hg
  exact hg


end HardParameters

/-- Unconditional upper estimates for the minima. The controllers themselves
are supplied by `upper_rates`. -/
theorem budget_rates (F : ClassAt n) (hF : ∀ I, F I → LawTypes d I)
    (hn : 0 < n) (he : 0 ≤ ε) (ht : 3 ≤ budgetScale n ε) :
    (flagBudgetMin F ε:ℝ) ≤ 2 * budgetScale n ε ∧
      (Bits F ε:ℝ) ≤ 3 * d * logb 2 (budgetScale n ε) := by
  obtain ⟨hf,hb⟩ := budget_le F hF hn he
  exact ⟨(Nat.cast_le.mpr hf).trans (flagBudget_le he ht),
    (Nat.cast_le.mpr hb).trans (counterBudget_le d he ht)⟩

/-- There are positive constants `a,b,u,v` and a threshold `T₀ ≥ 3` such that,
for every `n ≥ 3` and `ε ≥ 0` with `T = budgetScale n ε ≥ T₀`, the minimum bit
budget for `F n` lies in `[a log₂ T, b log₂ T]` and the minimum flag budget lies
in `[u T, v T]`. The constants apply also at zero error, when `T = n`. -/
def MatchingRates (F : ∀ n, ClassAt n) : Prop :=
  ∃ a b u v T₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < u ∧ 0 < v ∧ 3 ≤ T₀ ∧
    ∀ n : ℕ, 3 ≤ n → ∀ ε : ℝ, 0 ≤ ε → T₀ ≤ budgetScale n ε →
      (Bits (F n) ε:ℝ) ∈ Set.Icc (a * logb 2 (budgetScale n ε)) (b * logb 2 (budgetScale n ε)) ∧
      (flagBudgetMin (F n) ε:ℝ) ∈ Set.Icc (u * budgetScale n ε) (v * budgetScale n ε)

namespace HardParameters
variable (p : HardParameters)

/-- The same witness family gives matching rates on every intermediate
class, from two populations up to a fixed number of laws. -/
theorem matching_rates (H : p.HardFamily c) (Hcmp : c ≤ c_adaptive)
    (F : ∀ n, ClassAt n) (hd : 3 ≤ d)
    (hl : ∀ n I, TwoPopulations I → F n I)
    (hu : ∀ n I, F n I → LawTypes d I) : MatchingRates F := by
  have ha := p.flags.1
  have hb := p.states.1
  have hf := p.fraction_pos
  have h3 : 3 ≤ p.cutoff := le_max_left _ _
  have : 0 < d := by omega
  refine ⟨p.β/2,3*d,p.α*(p.fraction/2),2,p.cutoff,by positivity,by positivity,
    by positivity,by norm_num,h3,?_⟩
  intro n hn ε he ht
  obtain ⟨h1,h2⟩ := p.lower_budgets H Hcmp (F n) (hl n) he ht
  obtain ⟨h3,h4⟩ := budget_rates (F n) (hu n) (by omega) he (h3.trans ht)
  exact ⟨⟨h2,h4⟩,⟨h1,h3⟩⟩

/-- Two populations need logarithmically many bits and linearly many flags
in the common scale. Only the lower inequalities use comparison. -/
theorem two_rates (H : p.HardFamily c) (Hcmp : c ≤ c_adaptive) :
    MatchingRates (fun _ ↦ TwoPopulations) :=
  p.matching_rates H Hcmp _ (le_refl 3) (fun _ _ h ↦ h) (fun _ _ h ↦ h.types le_rfl)

/-- The same orders hold for any fixed allowance of at least three laws. -/
theorem law_rates (H : p.HardFamily c) (Hcmp : c ≤ c_adaptive) (hd : 3 ≤ d) :
    MatchingRates (fun _ ↦ LawTypes d) :=
  p.matching_rates H Hcmp _ hd (fun _ _ h ↦ h.types hd) (fun _ _ h ↦ h)

end HardParameters

end ProphetSeparation.WidthBarrier

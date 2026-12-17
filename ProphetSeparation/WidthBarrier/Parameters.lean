module

public import ProphetSeparation.WidthBarrier.Family
public import ProphetSeparation.WidthBarrier.Depletion
public import ProphetSeparation.WidthBarrier.Rounding
public import ProphetSeparation.WidthBarrier.ProphetError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the strip estimate to a common finite obstruction

Choose the strip width, the flag fraction and the state exponent before
choosing the two population sizes. Round once for all admissible controllers.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open Real

/-- A uniform bound for the advantage over the reference rule, given
a bound for every predictor with one extra state for stopping. -/
def StripBound (G : BaseGame) : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ {n m N k S : ℕ} (D : Pools n m N) (H : Large G m N)
      (C : Controller n k S) (ρ L : ℝ),
      4*m ≤ N → k ≤ m → 0 < ρ → 0 ≤ L →
      (∀ P : Program m (S+1), (∑ i, |P.corr i|) ≤ L) →
      C.reward (H.game D) (some D.s) - timedReward (H.game D) (reference G D) ≤
        K*(ρ*((1+√(k:ℝ)+L)/m + 1/√(N:ℝ)) + 1/((m:ℝ)^2*ρ^2))

namespace Parameters

variable {G : BaseGame} {u K : ℝ} {n m N k S : ℕ}

private def rounding (G : BaseGame) := G.g.d + |G.g.benchmark-G.g.d| + 1

private theorem rounding_pos (G : BaseGame) : 0 < rounding G := by
  have := G.drift_pos
  unfold rounding
  positivity

/-- Combined coefficient of the scaled errors from the strips, the
reference correction and the change in the prophet. -/
private def cost (G : BaseGame) (K : ℝ) :=
  5*K + 2*depletionConstant G + |c_running| * rounding G

private theorem small (G : BaseGame) (hk : 0 < K) :
    ∃ u : ℝ, u ∈ Set.Ioc (0:ℝ) 1 ∧
      cost G K * u ≤ G.deficit/2 ∧ rounding G * u ≤ G.g.benchmark/2 := by
  have hr := rounding_pos G
  have hc : 0 < cost G K := by
    have := depletionConstant_nonneg G
    unfold cost
    positivity
  have hd := G.deficit_pos
  have hb := G.bench_pos
  refine ⟨min 1 (min (G.deficit/2 / cost G K) (G.g.benchmark/2 / rounding G)),
    ⟨by positivity,min_le_left ..⟩,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hc).mp ((min_le_right ..).trans (min_le_left ..))
  · rw [mul_comm]
    exact (le_div_iff₀ hr).mp ((min_le_right ..).trans (min_le_right ..))

private def frac (u : ℝ) := (u^2)^2

private lemma frac_mem (hu : u ∈ Set.Ioc (0:ℝ) 1) : frac u ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨pow_pos (pow_pos hu.1 _) _,pow_le_one₀ (sq_nonneg _) (pow_le_one₀ hu.1.le hu.2)⟩

private lemma frac_le (hu : u ∈ Set.Ioc (0:ℝ) 1) : frac u ≤ u := by
  rw [frac,← pow_mul]
  exact pow_le_of_le_one hu.1.le hu.2 (by decide)

private structure Sizes (G : BaseGame) (u : ℝ) (m N : ℕ) : Prop where
  large : Large G m N
  four : 4 ≤ m
  many : 4*m ≤ N
  big : 2 ≤ (m:ℝ)^(frac u/64)
  special : 1/(m:ℝ) ≤ frac u
  background : (m:ℝ)/N ≤ frac u

/-- A common lower threshold suffices for both the number of special
labels and the background multiplier. -/
private theorem sizes (G : BaseGame) (hu : u ∈ Set.Ioc (0:ℝ) 1) :
    ∃ Q : ℕ, 4 ≤ Q ∧ ∀ m N : ℕ, Q ≤ m → Q*m ≤ N → Sizes G u m N := by
  have hp := (frac_mem hu).1
  obtain ⟨Q,hQ⟩ := exists_nat_gt (max 4 (max (1 / frac u)
    (max (2*(massBound G+1)) (max (G.cap/G.g.d) ((2:ℝ)^((frac u/64)⁻¹))))))
  simp only [max_lt_iff] at hQ
  obtain ⟨hf,hq,hr,hc,hw⟩ := hQ
  have h4 : 4 ≤ Q := by exact_mod_cast hf.le
  refine ⟨Q,h4,fun m N hm hn ↦ ?_⟩
  have hmany := (Nat.mul_le_mul_right m h4).trans hn
  have hmn : m ≤ N := by omega
  have hm' : (Q:ℝ) ≤ m := Nat.cast_le.mpr hm
  have hn' : (Q:ℝ) ≤ N := Nat.cast_le.mpr (hm.trans hmn)
  have hm0 : 0 < (m:ℝ) := by linarith only [hf,hm']
  have hn0 : 0 < (N:ℝ) := by linarith only [hf,hn']
  have hN : (Q:ℝ)*m ≤ N := by exact_mod_cast hn
  have hd := G.drift_pos
  have hL : Large G m N :=
    ⟨by omega,hmn,hr.le.trans hn', (div_lt_iff₀ hd).mp (hc.trans_le hn')⟩
  refine ⟨hL,h4.trans hm,hmany,?_,?_,?_⟩
  · have hβ : 0 < frac u/64 := by positivity
    have h := rpow_le_rpow (by positivity) (hw.le.trans hm') hβ.le
    rwa [rpow_inv_rpow (by norm_num) hβ.ne'] at h
  · exact (one_div_le (by positivity : 0 < (m:ℝ)) hp).mpr (hq.le.trans hm')
  · rw [div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hp).mp hq).le
      (Nat.cast_nonneg (α := ℝ) m)
    linarith only [h,mul_le_mul_of_nonneg_left hN hp.le]

/-- Use δ = u², α = δ² and ρ = 1/(u√m). After scaling by m the
four contributions in the near strip are each at most u. The far
strip contributes u². -/
private lemma strip_cost {a b j : ℝ} (hu : u ∈ Set.Ioc (0:ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) (hj : 0 ≤ j)
    (hs : 1/a ≤ frac u) (ht : a/b ≤ frac u) (hk : j ≤ frac u*a) :
    let ρ := 1/(u*√a)
    a*(ρ*((1+√j+u^2*√a)/a + 1/√b) + 1/(a^2*ρ^2)) ≤ 5*u := by
  intro ρ
  have hp := hu.1
  have hx : a * ρ = √a / u := by
    dsimp [ρ]
    rw [mul_one_div,mul_comm u,← div_div,div_sqrt]
  have hy : a*(1/(a^2*ρ^2)) = u^2 := by
    rw [← mul_pow,hx,div_pow,sq_sqrt ha.le]
    field_simp
  have hz : √(1/a)+√(j/a)+u^2+√(a/b) ≤ 4*u^2 := by
    linarith only [sqrt_le_iff.mpr ⟨sq_nonneg u,hs⟩,
      sqrt_le_iff.mpr ⟨sq_nonneg u,ht⟩,
      sqrt_le_iff.mpr ⟨sq_nonneg u,(div_le_iff₀ ha).mpr hk⟩]
  rw [sqrt_div zero_le_one,sqrt_one,sqrt_div hj,sqrt_div ha.le] at hz
  rw [mul_add,← mul_assoc,hx,hy]
  have he : √a / u * ((1+√j+u^2*√a)/a + 1/√b) =
      (1/√a + √j/√a + u^2 + √a/√b)/u := by
    field_simp
    simp only [sq_sqrt ha.le]
  rw [he]
  have hu' := (div_le_iff₀ hp).mpr (show 1/√a + √j/√a + u^2 + √a/√b ≤ 4*u*u by
    linarith only [hz])
  linarith only [hu',pow_le_of_le_one hu.1.le hu.2 (by decide : 2 ≠ 0)]

private lemma scaled_prophet {I : Instance n} (D : Pools n m N) (h : Sizes G u m N)
    (hu : u ∈ Set.Ioc (0:ℝ) 1)
    (h₁ : prophet I ≤ General.prophet (h.large.game D))
    (h₂ : General.prophet (h.large.game D) ≤ prophet I + 1/(m:ℝ)^2) :
    (m:ℝ)*|G.g.benchmark - prophet I| ≤ rounding G*u := by
  have hm : 0 < m := lt_of_lt_of_le (by decide) h.four
  have hm' : 0 < (m:ℝ) := by positivity
  have hb := unrounded_prophet_error G D hm h.large.bg_pos h.large.separation
  let a := G.g.d + |G.g.benchmark-G.g.d|
  have he : |General.prophet (h.large.game D) - G.g.benchmark| ≤ a/N := hb
  have ha : 0 ≤ a := add_nonneg G.drift_pos.le (abs_nonneg _)
  have hd : |G.g.benchmark - prophet I| ≤ a/N + 1/(m:ℝ)^2 := by
    rw [abs_sub_le_iff] at he ⊢
    constructor <;> linarith only [he.1,he.2,h₁,h₂,show 0 ≤ 1/(m:ℝ)^2 by positivity]
  refine (mul_le_mul_of_nonneg_left hd hm'.le).trans ?_
  change _ ≤ (a+1)*u
  rw [mul_add,show (m:ℝ)*(a/N) = a*((m:ℝ)/N) by ring,
      show (m:ℝ)*(1/(m:ℝ)^2) = 1/m by field_simp]
  linarith only [mul_le_mul_of_nonneg_left (h.background.trans (frac_le hu)) ha,
    h.special.trans (frac_le hu)]

private lemma scaled_reference (D : Pools n m N) (h : Sizes G u m N)
    (hu : u ∈ Set.Ioc (0:ℝ) 1) :
    (m:ℝ) * (timedReward (h.large.game D) (reference G D) - G.g.online) + G.deficit ≤
      2*depletionConstant G*u := by
  refine ((le_abs_self _).trans (reference_depletion D h.large)).trans ?_
  rw [mul_comm 2,mul_assoc,two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (h.special.trans (frac_le hu))
    (h.background.trans (frac_le hu))) (depletionConstant_nonneg G)

private def gap (G : BaseGame) := min 1 (G.deficit / (4*G.g.benchmark))

private lemma gap_mem (G : BaseGame) : gap G ∈ Set.Ioc (0:ℝ) 1 := by
  have := G.bench_pos
  have := G.deficit_pos
  exact ⟨by unfold gap; positivity,min_le_left ..⟩

private lemma prophet_range {P : ℝ} (hm : 1 ≤ (m:ℝ))
    (hp : (m:ℝ)*|G.g.benchmark - P| ≤ rounding G*u)
    (hr : rounding G*u ≤ G.g.benchmark/2) :
    0 < P ∧ P ≤ 2*G.g.benchmark := by
  have h := (le_mul_of_one_le_left (abs_nonneg _) hm).trans (hp.trans hr)
  rw [abs_sub_le_iff] at h
  constructor <;> linarith only [G.bench_pos,h.1,h.2]

private lemma ratio {P y z : ℝ} (hm : 0 < (m:ℝ))
    (hp : 0 < P) (hb : P ≤ 2*G.g.benchmark)
    (hc : cost G K*u ≤ G.deficit/2)
    (he : (m:ℝ)*|G.g.benchmark - P| ≤ rounding G*u)
    (hr : (m:ℝ)*(z-G.g.online)+G.deficit ≤ 2*depletionConstant G*u)
    (hi : (m:ℝ)*(y-z) ≤ 5*K*u) :
    y / P ≤ c_running - gap G / m := by
  have herr : c_running*((m:ℝ)*(G.g.benchmark-P)) ≤ |c_running| * (rounding G*u) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hm]
    exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
  have hg : gap G * P ≤ G.deficit/2 := by
    refine (mul_le_mul_of_nonneg_left hb (gap_mem G).1.le).trans ?_
    have h := (le_div_iff₀ (by have := G.bench_pos;positivity)).mp
      (show gap G ≤ G.deficit/(4*G.g.benchmark) from min_le_right ..)
    linarith only [h]
  rw [G.minimizes] at hr
  unfold cost at hc
  rw [div_le_iff₀ hp,sub_mul,div_mul_eq_mul_div,le_sub_iff_add_le]
  apply le_of_mul_le_mul_left _ hm
  rw [mul_add,mul_div_cancel₀ _ hm.ne']
  linarith only [herr,hg,hc,hr,hi]

end Parameters

open Parameters in
/-- One finite instance at each allowed pair of sizes obstructs all the
stated flag and state budgets simultaneously. The comparison is to the
running-reward benchmark and uses no comparison with the adaptive infimum. -/
theorem hard_of_strips (G : BaseGame) (h : StripBound G) :
    ∃ p : HardParameters, p.HardFamily c_running := by
  obtain ⟨K,hK,hstrip⟩ := h
  obtain ⟨u,hu,hc,hr⟩ := small G hK
  obtain ⟨Q,hQ,hsize⟩ := sizes G hu
  have hf := frac_mem hu
  have hβ : frac u/64 ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨div_pos hf.1 (by norm_num),div_le_self hf.1.le (by norm_num) |>.trans hf.2⟩
  refine ⟨⟨Q,Q,frac u,frac u/64,gap G,hQ,hQ,hf,hβ,gap_mem G⟩,?_⟩
  intro m N hm hN
  have hs := hsize m N hm hN
  have hm0 := hs.large.pos
  have hn0 := hs.large.bg_pos
  obtain ⟨D⟩ := pools_exist (n := 1+m+N) (m := m) (N := N) rfl
  obtain ⟨I,_,hpop,h₁,h₂,hplay⟩ := rounded_instance G D hm0 hn0 hs.large.separation
  have he := scaled_prophet D hs hu (I := I) h₁ h₂
  obtain ⟨hp,hb⟩ := prophet_range (by exact_mod_cast hm0) he hr
  refine ⟨I,D.s,hp,hpop,?_⟩
  intro k S _ hk hS C
  change (k:ℝ) ≤ frac u*m at hk
  have hkm : k ≤ m := by
    exact_mod_cast hk.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hf.2)
  have hu0 := hu.1
  let ρ := 1/(u*√(m:ℝ))
  let L := u^2*√(m:ℝ)
  have hL (P : Program m (S+1)) : (∑ i, |P.corr i|) ≤ L :=
    predictor_small P (pow_pos hu0 2) hs.four hs.big hS
  let C' := C.simulate (grid_measurable m G.cap (prize G N))
  have ht := hstrip D hs.large C' ρ L hs.many hkm
    (by unfold ρ;positivity) (by unfold L;positivity) hL
  have hw := strip_cost hu (Nat.cast_pos.mpr hm0) (Nat.cast_pos.mpr hn0)
    (Nat.cast_nonneg k) hs.special hs.background hk
  refine ratio (Nat.cast_pos.mpr hm0) hp hb hc he (scaled_reference D hs hu) ?_
  have hsim : C.reward (General.embed I) (some D.s) ≤ C'.reward (hs.large.game D) (some D.s) :=
    hplay k S C (some D.s)
  refine (mul_le_mul_of_nonneg_left ((sub_le_sub hsim le_rfl).trans ht)
    (Nat.cast_nonneg m)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hw hK.le).trans_eq (by ring)

end ProphetSeparation.WidthBarrier

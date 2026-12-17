module

public import ProphetSeparation.Flags.Selection
public import ProphetSeparation.Flags.SharpProxy
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharpness for the proxy step

The harmonic family bounds the loss of comparing two expected maxima.
It gives no upper bound on the performance of flag policies.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Flags
open Finset Real Filter SharpProxy
open scoped Topology

/-- Label j (numbered from one) offers j/N with probability 1/j. -/
def exampleLaw (N : ℕ) : Instance N := fun j ↦
  let a := ((j.val:ℝ)+1)/N
  let p := 1/((j.val:ℝ)+1)
  have hn : 0 < N := Nat.zero_lt_of_lt j.isLt
  have ha : 0 < a := by unfold a; positivity
  { support := {0, a}
    mass := fun v ↦ if v = 0 then 1-p else p
    value_nonneg := by simp [ha.le]
    mass_nonneg := by
      intro v _
      split
      · exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by simp))
      · unfold p; positivity
    total := by simp [ha.ne,ha.ne'] }

namespace Example
variable {N : ℕ}

def grid (N : ℕ) : Prices where
  N := N
  x j := ((N-j : ℕ) : ℝ)/N
  last := by simp
  step j _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)

theorem covers (j : Fin N) (v) (hv : v ∈ (exampleLaw N j).support) : (grid N).Covers v := by
  simp [exampleLaw] at hv
  rcases hv with rfl | rfl
  · exact ⟨N,le_rfl,(grid N).last⟩
  · refine ⟨N-(j.val+1), Nat.sub_le .., ?_⟩
    simp [grid, Nat.sub_sub_self j.isLt]

theorem at_price (j : Fin N) (r : ℕ) : tail (exampleLaw N j) (r/(N:ℝ)) = q r j := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  have ha : 0 < ((j.val:ℝ)+1)/N := by positivity
  have he : (r:ℝ)/N < ((j.val:ℝ)+1)/N ↔ r ≤ j.val := by
    rw [div_lt_div_iff_of_pos_right hn]
    exact_mod_cast Nat.lt_succ_iff
  simp [tail, Law.mean, exampleLaw, ha.ne, ha.ne', not_lt.mpr (show 0 ≤ (r:ℝ)/N by positivity),
    he, q]

def omitted (K : Finset (Fin N)) := (univ \ K).image Fin.val

theorem pooled (K : Finset (Fin N)) (r : ℕ) :
    pooledHit (exampleLaw N) K (r/(N:ℝ)) = 1 - ∏ j ∈ range N, fail (omitted K) r j := by
  rw [pooledHit, ← sum_neg_distrib, Real.exp_sum, ← Fin.prod_univ_eq_prod_range,
    ← prod_sdiff (subset_univ K), mul_comm]
  refine congrArg (fun z : ℝ ↦ 1-z) (congrArg₂ (· * ·) (prod_congr rfl ?_) (prod_congr rfl ?_))
  · intro j hj
    simp [fail, mem_image_of_mem Fin.val hj, at_price, omitted]
  · intro j hj
    have h : j.val ∉ omitted K := by
      intro hm
      obtain ⟨l,hl,he⟩ := mem_image.mp hm
      exact (mem_sdiff.mp hl).2 ((Fin.ext he).symm ▸ hj)
    simp [fail,h,at_price]

theorem amount (K : Finset (Fin N)) :
    proxy (exampleLaw N) K = SharpProxy.value N (omitted K) := by
  rw [(grid N).proxy_sum _ covers, SharpProxy.value, sum_range_succ']
  simp only [Prices.width, grid, Nat.add_sub_cancel, Nat.zero_sub, sub_self, zero_mul, add_zero]
  rw [← sum_range_reflect (fun r ↦ 1 - ∏ j ∈ range N, fail (omitted K) r j) N, sum_div]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' := mem_range.mp hj
  rw [pooled, show N-1-j = N-(j+1) by omega, show N-j = N-(j+1)+1 by omega,
    Nat.cast_add, Nat.cast_one]
  ring

theorem original (N : ℕ) (hn : 0 < N) :
    prophet (exampleLaw N) = ((N:ℝ)+1)/(2*N) := by
  have he := amount (N := N) univ
  have hh : omitted (univ : Finset (Fin N)) = ∅ := by simp [omitted]
  rw [hh, original_value hn] at he
  rw [prophet_integral, ← he]
  simp [proxy,hit]

theorem positive (hn : 0 < N) (K : Finset (Fin N)) : 0 < proxy (exampleLaw N) K := by
  rw [amount, SharpProxy.value]
  refine div_pos (sum_pos (fun r hr ↦ sub_pos.mpr ?_) (nonempty_range_iff.mpr hn.ne'))
    (Nat.cast_pos.mpr hn)
  have h : 0 < ∑ j ∈ range N, q r j := by
    refine sum_pos' (fun j _ ↦ (qmem r j).1) ⟨r,hr,?_⟩
    simp [q]
    positivity
  apply lt_of_le_of_lt _ (Real.exp_lt_one_iff.mpr (neg_neg_of_pos h))
  rw [← sum_neg_distrib, exp_sum]
  refine prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_) <;> unfold fail <;> split
  · exact (exp_pos _).le
  · exact sub_nonneg.mpr (qmem _ _).2
  · exact le_rfl
  · linarith only [add_one_le_exp (-q r j)]

end Example

/-- A uniform lower bound for k times the relative proxy loss, with N = 2k. -/
def sharpBound (k : ℕ) : ℝ :=
  (k:ℝ) * (k - ∑ j ∈ range (2*k), 1/((j:ℝ)+1)) / (2*(↑(2*k):ℝ)*(↑(2*k)+1))

/-- The harmonic instance with twice as many labels as the flag budget. -/
def sharpInstance (k : ℕ) : Instance (2*k) := exampleLaw (2*k)

/-- Uniform lower bound on the relative loss from pooling, scaled by k.
The finite bound is informative only for k ≥ 3. Its asymptotic content is
the limit 1/8 in `sharpBound_limit`, for the proxy comparison alone. -/
theorem proxy_sharp {k : ℕ} (hk : 0 < k) (K : Finset (Fin (2*k))) (hb : K.card ≤ k) :
    0 < proxy (sharpInstance k) K ∧ proxy (sharpInstance k) K ≤ prophet (sharpInstance k) ∧
    sharpBound k ≤ k * (prophet (sharpInstance k) / proxy (sharpInstance k) K - 1) := by
  unfold sharpInstance
  have hn : 0 < 2*k := by omega
  have hp := Example.positive hn K
  have hu := proxy_le (exampleLaw (2*k)) K
  refine ⟨hp,hu,?_⟩
  have hsub : Example.omitted K ⊆ range (2*k) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr i.isLt
  have hc : k ≤ (Example.omitted K).card := by
    rw [Example.omitted, card_image_of_injective _ Fin.val_injective,
      card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  have hg := uniform_gap _ hsub hc
  rw [original_value hn, ← Example.amount, ← Example.original _ hn] at hg
  rw [div_sub_one hp.ne']
  calc
    _ = k * (((k:ℝ) - ∑ j ∈ range (2*k), 1/((j:ℝ)+1)) / (4*(↑(2*k):ℝ)^2) /
        prophet (exampleLaw (2*k))) := by
      unfold sharpBound
      rw [Example.original _ hn]
      field_simp
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hg (hp.trans_le hu).le).trans
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hu) hp hu)) (Nat.cast_nonneg _)

theorem sharpBound_limit : Tendsto sharpBound atTop (𝓝 (1/8)) := by
  have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).cesaro.comp
    (show Tendsto (fun k : ℕ ↦ 2*k) atTop atTop from
      tendsto_atTop_mono (fun k ↦ show k ≤ 2*k by omega) tendsto_id)
  have hi := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).sub (hh.const_mul 2)).div
    (((hi.const_add 2).const_mul 4)) (by norm_num)
  norm_num at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [Pi.div_apply, sharpBound, Nat.cast_mul, Nat.cast_ofNat, one_div]
  field_simp
  ring

end ProphetSeparation.Flags

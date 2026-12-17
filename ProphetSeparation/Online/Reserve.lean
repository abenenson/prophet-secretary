module

public import ProphetSeparation.Online.Scan
public import ProphetSeparation.Online.Funded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace ProphetSeparation.Online
open Finset

open Flags

namespace Market
variable {n : ℕ} (m : Market n)

open Scan
variable {η : ℝ}

private theorem small_powers (h : 0 < η) (he : η ≤ 1/100) :
    4*η^3 ≤ η ∧ η^4 ≤ 1/2 := by
  have h1 : η ≤ 1 := by linarith
  have h2 := pow_le_pow_of_le_one h.le h1 (by decide : 2 ≤ 3)
  have h4 := pow_le_pow_of_le_one h.le h1 (by decide : 1 ≤ 4)
  constructor <;> nlinarith

/-- Size of the weak-test suffix, for a large fallback. -/
theorem reserve {s H : ℕ} {y : ℝ} (hs : H+s = n) (h : 0 < η) (he : η ≤ 1/100)
    (hy : target η s ≤ y) (hy' : y ≤ n) :
    ∃ b ≤ H, (b:ℝ) ≤ η*H ∧ 1-η ≤ weight n H b ∧
      1/(1+b*(y/n)) ≤ η := by
  let M := max 1 (s:ℝ)
  have hm : 1 ≤ M := le_max_left _ _
  have hms : (s:ℝ) ≤ M := le_max_right _ _
  have hp : 0 < M := by linarith
  let d := η^3/M
  have hd : 0 < d := by positivity
  have hd' : d ≤ η^3 := div_le_self (by positivity) hm
  have hm' : M ≤ η^4*n := by
    have hv := hy.trans hy'
    unfold target at hv
    change (1/η)^4 * M ≤ n at hv
    rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm] at hv
    exact hv
  have hn : (0:ℝ) < n := by
    by_contra! hn
    linarith only [hm',hp,mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h.le 4) hn]
  obtain ⟨h₃,h₄⟩ := small_powers h he
  have hcard : (H:ℝ)+s = n := by exact_mod_cast hs
  have hH : (n:ℝ) ≤ 2*H := by
    linarith only [hcard,hms,hm',mul_le_mul_of_nonneg_right h₄ hn.le]
  have ht : 1/η ≤ d*y := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hy hd.le)
    change 1/η = η^3/M*((1/η)^4*M)
    field_simp
  have ht' : 1 ≤ d*n := by
    refine le_trans ?_ (ht.trans (mul_le_mul_of_nonneg_left hy' hd.le))
    linarith [large h he]
  let b := ⌈d*n⌉₊
  have hb : (b:ℝ) ≤ 2*d*n := by
    linarith only [ht',show (b:ℝ) < d*n+1 from Nat.ceil_lt_add_one (by positivity)]
  have hb' : (b:ℝ) ≤ η*H := by
    have hmul := mul_le_mul_of_nonneg_right hd' hn.le
    linarith only [hb,hmul,mul_le_mul_of_nonneg_left hH (pow_nonneg h.le 3),
      mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α := ℝ) H)]
  have hbH : b ≤ H := by
    have h₁ : η ≤ 1 := by linarith
    exact_mod_cast hb'.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) h₁)
  refine ⟨b,hbH,hb',?_,?_⟩
  · refine le_trans ?_ (weight_lower (by omega : H ≤ n) (by omega : b ≤ n))
    rw [show n-H = s by omega]
    apply sub_le_sub_left
    rw [div_le_iff₀ hn]
    have hdm : M*d = η^3 := by unfold d; field_simp
    have hle := mul_le_mul hms hb (Nat.cast_nonneg _) hp.le
    linarith only [hle,mul_le_mul_of_nonneg_right h₃ hn.le,
      congrArg (·*(n:ℝ)) hdm,mul_nonneg (pow_nonneg h.le 3) hn.le]
  · have hy0 : 0 ≤ y := (show 0 ≤ target η s by unfold target; positivity).trans hy
    have hl : 1/η ≤ b*(y/n) := by
      refine ht.trans ((le_of_eq ?_).trans
        (mul_le_mul_of_nonneg_right (Nat.le_ceil (d*n)) (div_nonneg hy0 hn.le)))
      field_simp
    rw [div_le_iff₀ h] at hl
    rw [div_le_iff₀ (by positivity)]
    linarith only [hl,h]

theorem parameters (K : Finset (Fin n)) (hK : m.L = univ \ K)
    (h : 0 < η) (he : η ≤ 1/100) (hq : m.q ≤ 4*online m.I)
    (hs : m.q ≤ η*online m.I ∨ target η K.card ≤ hits m.I (m.q-η*online m.I)) :
    ∃ b ≤ m.L.card, (b:ℝ) ≤ η*m.L.card ∧ 1-η ≤ weight n m.L.card b ∧
      ∃ t ∈ Set.Icc 0 m.q, m.allowance b t univ ≤ 5*η*online m.I := by
  have ho := online_nonneg m.I
  by_cases hs' : m.q ≤ η*online m.I
  · refine ⟨0,by omega,by simp [mul_nonneg h.le],by simp [weight,h.le],
      0,⟨le_rfl,m.hq⟩,?_⟩
    simp only [allowance,sub_zero,zero_mul,add_zero,Sample.const (Nat.zero_le _)]
    linarith only [hs',mul_nonneg h.le ho]
  replace hs := hs.resolve_left hs'
  let t := m.q-η*online m.I
  have ht : t ∈ Set.Icc 0 m.q :=
    ⟨sub_nonneg.mpr (le_of_not_ge hs'),sub_le_self _ (mul_nonneg h.le ho)⟩
  have hc : m.L.card + K.card = n := by
    rw [hK,card_sdiff_add_card_eq_card (subset_univ K)]; simp
  obtain ⟨b,hb,hb',hw,hm⟩ := reserve hc h he hs (hits_le m.I _)
  refine ⟨b,hb,hb',hw,t,ht,?_⟩
  have hbU : b ≤ (univ : Finset (Fin n)).card := by simp; omega
  have hf := Sample.miss hbU (fun i ↦ qual (m.I i) t) (fun i _ ↦ qual_mem _ _)
  rw [card_univ,Fintype.card_fin] at hf
  rw [allowance,Sample.add,Sample.const hbU,Sample.mul]
  have ha : Sample.avg univ b (m.failure t) ≤ η := hf.trans hm
  have hle := mul_le_mul_of_nonneg_left ha ht.1
  have ht' : m.q-t = η*online m.I := by unfold t; ring
  rw [ht']
  linarith only [hle,mul_le_mul_of_nonneg_right (ht.2.trans hq) h.le]

end Market

end ProphetSeparation.Online

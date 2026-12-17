module

public import ProphetSeparation.Online.Market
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

/-- Evaluate the active prefix with R unrevealed light identities.
Only l of them appear in the prefix. With opt false, the comparison
threshold is used even though evaluation keeps the exact set R. -/
def evalAux (opt : Bool) : ℕ → Finset (Fin n) → Finset (Fin n) → ℝ
  | 0,_,_ => m.q
  | k+1,C,R =>
    let l := k+1-C.card
    ((∑ i ∈ C, U (m.I i) opt (m.W (C.erase i) l) (evalAux opt k (C.erase i) R)) +
      l * ((∑ i ∈ R, U (m.I i) opt (m.W C (l-1)) (evalAux opt k C (R.erase i))) / R.card)) /
      ((k:ℝ)+1)

def F (opt : Bool) (C : Finset (Fin n)) (l : ℕ) (R : Finset (Fin n)) :=
  m.evalAux opt (C.card+l) C R

def light (opt : Bool) (C : Finset (Fin n)) (l : ℕ) (R : Finset (Fin n)) :=
  (∑ i ∈ R, U (m.I i) opt (m.W C l) (m.F opt C l (R.erase i))) / R.card

@[simp] theorem F_empty (opt : Bool) (R : Finset (Fin n)) : m.F opt ∅ 0 R = m.q := by
  simp [F,evalAux]

theorem F_row (opt : Bool) (C : Finset (Fin n)) (l : ℕ) (R : Finset (Fin n)) :
    ((C.card:ℝ)+l) * m.F opt C l R =
      (∑ i ∈ C, U (m.I i) opt (m.W (C.erase i) l) (m.F opt (C.erase i) l R)) +
      l * m.light opt C (l-1) R := by
  by_cases h : C.card+l = 0
  · simp [card_eq_zero.mp (show C.card = 0 by omega),show l = 0 by omega]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h
  have hc : (C.card:ℝ)+l = k+1 := by exact_mod_cast hk
  rw [hc,F,hk,evalAux]
  rw [mul_div_cancel₀ _ (by positivity),show k+1-C.card = l by omega]
  congr 1
  · exact sum_congr rfl fun i hi ↦ by rw [F,card_erase_of_mem hi,show C.card-1+l = k by
      have := card_pos.mpr ⟨i,hi⟩; omega]
  · by_cases hl : l = 0
    · simp [hl]
    · simp only [light,F,show C.card+(l-1) = k by omega]

def residual (opt : Bool) (C : Finset (Fin n)) (l : ℕ) (R : Finset (Fin n)) :=
  |m.F opt C l R - m.W C l|

def shift (opt : Bool) (C : Finset (Fin n)) (l : ℕ) (R : Finset (Fin n)) :=
  |m.light opt C l R - T m.Q (m.W C l)|

theorem residual_le (opt : Bool) (C : Finset (Fin n)) (l : ℕ) (R : Finset (Fin n)) :
    ((C.card:ℝ)+l) * m.residual opt C l R ≤
      (∑ i ∈ C, m.residual opt (C.erase i) l R) + l * m.shift opt C (l-1) R := by
  unfold residual shift
  rw [← abs_of_nonneg (show 0 ≤ (C.card:ℝ)+l by positivity),← abs_mul,mul_sub,F_row,row,
    add_sub_add_comm,← sum_sub_distrib,← mul_sub]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ U_lip _ _ _ _)
  · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]

def delta (l : ℕ) := gain m.Q (m.v l)

def err (τ : ℝ) (l : ℕ) := Real.sqrt (τ * m.delta l / (l+1))
def total (τ : ℝ) (l : ℕ) := ∑ j ∈ range l, m.err τ j

theorem total_mono (τ : ℝ) : Monotone (m.total τ) := by
  apply monotone_nat_of_le_succ
  intro l
  rw [total,total,sum_range_succ]
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

theorem shift_le {τ : ℝ} (hτ : 0 ≤ τ)
    (ha : ∀ i ∈ m.L, gain (m.I i) m.q ≤ τ)
    (opt : Bool) (C : Finset (Fin n)) (l b : ℕ) (hu : b+l+1 ≤ m.L.card) :
    Sample.avg m.L (b+l+1) (m.shift opt C l) ≤
      Sample.avg m.L (b+l) (m.residual opt C l) + m.err τ l := by
  let z := m.W C l
  let a := fun i ↦ gain (m.I i) z
  have hz := m.nn C l
  have hd : (∑ i ∈ m.L, a i) / m.L.card ≤ m.delta l := by
    rw [delta,Q_gain _ _ (m.hq.trans (m.v_ge _))]
    exact div_le_div_of_nonneg_right
      (sum_le_sum fun i _ ↦ ganti _ (m.dominates C l)) (by positivity)
  have hb (i) (hi : i ∈ m.L) : a i ∈ Set.Icc 0 τ :=
    ⟨(gain_mem _ hz).1,(ganti _ ((m.v_ge l).trans (m.dominates C l))).trans (ha _ hi)⟩
  have he := Sample.deviation hu a hb hτ hd (by positivity : 0 < (l:ℝ)+1)
    (by push_cast; linarith)
  rw [Sample.tower hu]
  refine le_trans ?_ (add_le_add le_rfl he)
  rw [← Sample.add]
  apply Sample.mono hu
  intro R _ hR
  have hp : 0 < (R.card:ℝ) := by rw [hR]; positivity
  let y := (∑ i ∈ R, T (m.I i) z) / R.card
  refine (abs_sub_le _ y _).trans (add_le_add ?_ ?_)
  · unfold light y Sample.step
    rw [← sub_div,abs_div,abs_of_pos hp,← sum_sub_distrib]
    exact div_le_div_of_nonneg_right
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ U_lip _ _ _ _)) hp.le
  · have hy : y = z + (∑ i ∈ R, a i) / R.card := by
      simp only [y,T_eq,sum_add_distrib,sum_const,nsmul_eq_mul,add_div,
        mul_div_cancel_left₀ _ hp.ne',a]
    rw [hy,T_eq,Q_gain _ _ hz,hR]
    exact le_of_eq (congrArg abs (add_sub_add_left_eq_sub _ _ z))


/-- Average the absolute residual over unrevealed subsets *after* summing
the current gains. The bound is independent of the number of laws. -/
theorem average {τ : ℝ} (hτ : 0 ≤ τ) (ha : ∀ i ∈ m.L, gain (m.I i) m.q ≤ τ)
    (opt : Bool) (C : Finset (Fin n)) (l b : ℕ) (hu : b+l ≤ m.L.card) :
    Sample.avg m.L (b+l) (m.residual opt C l) ≤ m.total τ l := by
  induction C using Finset.strongInductionOn generalizing l with
  | _ C ih =>
    induction l using Nat.strong_induction_on with
    | ind l il =>
      by_cases hz : C.card+l = 0
      · have he : C = ∅ := card_eq_zero.mp (by omega)
        have hl : l = 0 := by omega
        subst l C
        unfold residual
        simp only [F_empty,empty,sub_self,abs_zero,Sample.const hu,total,range_zero,
          sum_empty,le_refl]
      have hp : 0 < (C.card:ℝ)+l := by exact_mod_cast Nat.pos_of_ne_zero hz
      apply le_of_mul_le_mul_left _ hp
      rw [← Sample.mul]
      refine (Sample.mono hu (fun R _ _ ↦ m.residual_le opt C l R)).trans ?_
      rw [Sample.add,Sample.sum _ _ C (fun i ↦ m.residual opt (C.erase i) l),
        Sample.mul,add_mul]
      refine add_le_add ?_ ?_
      · rw [← nsmul_eq_mul,← sum_const]
        exact sum_le_sum fun i hi ↦ ih _ (erase_ssubset hi) l hu
      · cases l with
        | zero => simp
        | succ l =>
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [total,sum_range_succ]
          exact (m.shift_le hτ ha opt C l b hu).trans
            (add_le_add (il l (Nat.lt_succ_self _) (by omega)) le_rfl)

theorem compare {τ : ℝ} (hτ : 0 ≤ τ) (ha : ∀ i ∈ m.L, gain (m.I i) m.q ≤ τ)
    (opt : Bool) (C : Finset (Fin n)) {l : ℕ} (hl : l ≤ m.L.card) :
    |m.F opt C l m.L - m.W C l| ≤ m.total τ m.L.card := by
  have he := m.average hτ ha opt C l (m.L.card-l) (by omega)
  rw [Nat.sub_add_cancel hl,Sample.full] at he
  exact he.trans (m.total_mono τ hl)


theorem upper (C R : Finset (Fin n)) (hd : Disjoint C R) :
    bestOf m.I (C ∪ R) ≤ m.F true C R.card R := by
  induction C using Finset.strongInductionOn generalizing R with
  | _ C ih =>
    induction R using Finset.strongInductionOn with
    | _ R ir =>
      by_cases he : C.card+R.card = 0
      · have hc : C = ∅ := card_eq_zero.mp (by omega)
        have hr : R = ∅ := card_eq_zero.mp (by omega)
        simpa [hc,hr,bestOf,bellman] using m.hq
      apply le_of_mul_le_mul_left _ (by exact_mod_cast Nat.pos_of_ne_zero he
        : 0 < (C.card:ℝ)+R.card)
      rw [F_row,← Nat.cast_add,← card_union_of_disjoint hd,best_sum,sum_union hd]
      apply add_le_add
      · refine sum_le_sum fun i hi ↦ ?_
        rw [erase_union_distrib,erase_eq_of_notMem (disjoint_left.mp hd hi)]
        exact T_mono _ (ih _ (erase_ssubset hi) _ (hd.mono_left (erase_subset _ _)))
      · by_cases hr : R = ∅
        · simp [hr]
        rw [light,mul_div_cancel₀ _ (by exact_mod_cast Nat.ne_of_gt (card_pos.mpr (nonempty_iff_ne_empty.mpr hr)))]
        refine sum_le_sum fun i hi ↦ ?_
        rw [erase_union_distrib,erase_eq_of_notMem (disjoint_right.mp hd hi),
          ← card_erase_of_mem hi]
        exact T_mono _ (ir _ (erase_ssubset hi) (hd.mono_right (erase_subset _ _)))

end Market

end ProphetSeparation.Online

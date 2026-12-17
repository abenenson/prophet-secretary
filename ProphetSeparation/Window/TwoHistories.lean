module

public import ProphetSeparation.Window.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separation on an interval forces positive regret

A type whose two continuation prices are separated throughout the
comparison interval must incur at least a fixed loss. The charge is
conditional on the type, so one can sum it against the original laws.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date Clock
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

variable (I : Instance n) (a : Rule n) (i j : Fin n)

def others : Finset (Fin n) := (univ.erase i).erase j

/-- Mean price after observing `i`, given that `j` has not yet arrived. -/
def present := liveMean I a (others i j) (fun S ↦ value I (insert j S))

/-- Mean price after observing `i`, given that `j` was rejected. -/
def absent := liveMean I a (others i j) (value I)

/-- Condition on either outcome for the distinguished other label. -/
structure Split : Prop where
  ne : j ≠ i
  survival : 0.1 ≤ stock I a univ 1
  rejection : 1 / 10^14 ≤ gone I a j early
  final : absent I a i j deadline ≤ 2 / 10^9
  sep : ∀ t ∈ band, jump ≤ (1-t) * (present I a i j t - absent I a i j t)

theorem survival_lower (hp : 0.1 ≤ stock I a univ 1) (U : Finset (Fin n))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0.1 ≤ stock I a U t := by
  exact hp.trans ((stock_antiOn I a univ ht ⟨zero_le_one,le_rfl⟩ ht.2).trans
    (stock_sub I a univ (subset_univ U) ht))

theorem reject_lower {t : ℝ} (ht : t ∈ band) (h : 1 / 10^14 ≤ gone I a j early) :
    1 / 10^14 ≤ gone I a j t := by
  exact h.trans (sub_nonneg.mp (gone_diff I a j ht.1).1)

theorem opposed {t : ℝ} (ht : t ∈ band) (h : Split I a i j) (v : ℝ)
    (hi : jump/4 ≤ present I a i j t - v) (lo : jump/4 ≤ v - absent I a i j t) :
    jump / 40 * (1 / 10^14) ≤ penalty I a (univ.erase i) i v t := by
  have ht' := band_mem ht
  have hm : 1 / (10:ℝ)^14 ≤ 1-t := by
    have hh := ht.2
    unfold deadline duration at hh
    linarith
  have hp := survival_lower I a h.survival (others i j) (Set.Ico_subset_Icc_self ht')
  have hp' := le_trans (by norm_num : (0 : ℝ) ≤ 0.1) hp
  have hj := jump_pos.le
  have hh := fork I a (others i j) i v (notMem_erase j (univ.erase i)) ht'
  rw [show insert j (others i j) = univ.erase i from
    insert_erase (mem_erase.mpr ⟨h.ne, mem_univ j⟩)] at hh
  refine le_trans ?_ hh
  have hk (w z d : ℝ) (hw : 1/10^14 ≤ w) (hz : 0 ≤ z) (hd : jump/4 ≤ d) :
      (1/10^14 : ℝ) * (0.1 * (z * (jump/4))) ≤ w * (stock I a (others i j) t * (z*d)) := by
    have hw' : 0 ≤ w := le_trans (by norm_num) hw
    gcongr
  have he := add_le_add
    (hk _ _ _ (reject_lower I a j ht h.rejection) (sub_nonneg.mpr (a.bounds i v t).2) lo)
    (hk _ _ _ hm (a.bounds i v t).1 hi)
  exact le_trans (le_of_eq (by ring)) he

/-- The charge per conflicting type before weighting by its own probability. -/
theorem unavoidable (ho : online I ≤ 1) (h : Split I a i j) (v : ℝ)
    (hv : 0.0001 ≤ v) (hy : v ≤ value I (univ.erase i) - 1/10^11) :
    1 / 10^59 ≤ charge I a i v := by
  have ht : early ∈ band := ⟨le_rfl, early_le⟩
  have hu : deadline ∈ band := ⟨early_le, le_rfl⟩
  have hj := notMem_erase j (univ.erase i)
  have hp := controlled_insert I (others i j) hj
  have hq := controlled_value I (others i j)
  have ha : jump/2 ≤ (1-early) * (present I a i j early - v) := by
    have he := live_ge I a _ _ hp (band_mem ht)
    rw [show insert j (others i j) = univ.erase i from
      insert_erase (mem_erase.mpr ⟨h.ne, mem_univ j⟩)] at he
    change (1-early) * _ ≤ present I a i j early at he
    unfold jump
    unfold early at he ⊢
    linarith [(value_le I (univ.erase i)).trans ho]
  have hb : jump/2 ≤ (1-deadline) * (v - absent I a i j deadline) := by
    have hf := h.final
    unfold jump
    unfold deadline duration at hf ⊢
    linarith
  obtain ⟨u, r, hul, hur, he, hw⟩ := overlap (present I a i j) (absent I a i j) v
    ((cont_live I a _ _).mono fun _ hg ↦ band_mem hg)
    (fun _ hs _ h₁ ↦ live_lipschitz I a _ _ hp ((value_le I _).trans ho)
      (band_mem hs) (band_mem h₁))
    (fun _ hs _ h₁ ↦ live_lipschitz I a _ _ hq ((value_le I _).trans ho)
      (band_mem hs) (band_mem h₁)) ha hb h.sep
  have hl : u ≤ r := sub_nonneg.mp (he.symm ▸ (div_nonneg jump_pos.le (by norm_num) : 0 ≤ jump / 16))
  have hk := charge_interval I a i v (band_mem hul).1 hl (band_mem hur).2.le
    (fun t ht ↦ opposed I a i j ⟨hul.1.trans ht.1, ht.2.trans hur.2⟩ h v (hw t ht).1 (hw t ht).2)
  rw [he] at hk
  exact le_trans (by norm_num [jump]) hk

end ProphetSeparation.Window

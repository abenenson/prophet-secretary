module

public import ProphetSeparation.Calibration.Activation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction of each label to single-atom increments

The difference between the two comparison hinges pays for the
current atom and carries forward a nonnegative correction for
the mass already processed. Ties of score do not require splitting.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration


open Set

open Clock Finset

variable {n : ℕ} {I : Instance n} {hn : 0 < n}
    (s : Schedule I (priority hn) (720 / 1000)) (i : Fin n) {u v : ℝ}

/-- Increment of the coalesced excess at the current terminal survival. -/
def incrementAt (v z : ℝ) :=
  let p := ahead (I i) v
  let q := p + (I i).mass v
  let t := exitAt s i v
  q * boosted s i q t z - p * boosted s i p t z

theorem increment_eq (v z : ℝ) :
    incrementAt s i v z =
      (I i).mass v * max (choiceProb I (priority hn) i v - own s i z) 0 +
      (ahead (I i) v + (I i).mass v) *
        gap s i (ahead (I i) v + (I i).mass v) (exitAt s i v) z -
      ahead (I i) v * gap s i (ahead (I i) v) (exitAt s i v) z := by
  simp only [incrementAt, gap, exit_own]
  ring

private theorem label_aux {z : ℝ} (hz : 0 ≤ z)
    (S : Finset ℝ) (hS : S ⊆ atoms (I i))
    (hU : ∀ x ∈ S, ∀ y ∈ atoms (I i), x < y → y ∈ S)
    {t : ℝ} (ht : 0 ≤ t) (hL : ∀ x ∈ S, t ≤ exitAt s i x) :
    ∑ x ∈ S, (I i).mass x * max (choiceProb I (priority hn) i x - own s i z) 0 +
      (∑ x ∈ S, (I i).mass x) * gap s i (∑ x ∈ S, (I i).mass x) t z ≤
      ∑ x ∈ S, incrementAt s i x z := by
  induction S using Finset.induction_on_max_value (fun x : ℝ ↦ -x) generalizing t with
  | empty => simp
  | insert v S hv hmin ih =>
    have ha := hS (mem_insert_self v S)
    have hu : S ⊆ atoms (I i) := fun u h ↦ hS (mem_insert_of_mem h)
    have hs (u : ℝ) (h : u ∈ S) : v < u :=
      lt_of_le_of_ne (neg_le_neg_iff.mp (hmin u h)) (fun he ↦ hv (he.symm ▸ h))
    have h' : S = (atoms (I i)).filter (v < ·) := by
      ext x
      refine ⟨fun h ↦ mem_filter.mpr ⟨hu h, hs _ h⟩, fun h ↦ ?_⟩
      obtain ⟨ha', hx⟩ := mem_filter.mp h
      exact (Finset.mem_insert.mp (hU v (mem_insert_self _ _) x ha' hx)).resolve_left hx.ne'
    have hh := ih hu (by
      intro x hx y hy hxy
      rw [h']
      exact mem_filter.mpr ⟨hy, (hs _ hx).trans hxy⟩) (exit_nonneg s i v)
      (fun x hx ↦ exit_mono s i ha (hu hx) (hs _ hx).le)
    have he : ∑ x ∈ S, (I i).mass x = ahead (I i) v := by rw [h']; rfl
    rw [he] at hh
    have H := active_prior s i ha
    have hg := mul_le_mul_of_nonneg_left (H.gap_mono ht (hL v (mem_insert_self _ _)) hz) H.mass
    simp only [sum_insert hv, he, add_comm ((I i).mass v) (ahead (I i) v)]
    rw [increment_eq]
    linarith only [hh, hg]

theorem excess_le_increments {z : ℝ} (hz : 0 ≤ z) :
    excess s i z ≤ ∑ v ∈ atoms (I i), incrementAt s i v z := by
  have h := label_aux s i hz (atoms (I i)) (Finset.Subset.refl _) (fun _ _ _ ha _ ↦ ha)
    (le_refl 0) (fun _ _ ↦ exit_nonneg s i _)
  rw [atom_total, one_mul] at h
  have hp : Prior s i 1 0 := by
    refine ⟨zero_le_one, le_rfl, ?_⟩
    intro x y hx hy ht
    have he := le_antisymm hy (ht.trans hx)
    simp [he]
  rw [excess, atom_mean]
  exact le_trans (le_add_of_nonneg_right (hp.gap_nonneg hz)) h

theorem residual_le_increments {z : ℝ} (hz : 0 ≤ z) :
    residual s z ≤ ∑ j, ∑ v ∈ atoms (I j), incrementAt s j v z :=
  sum_le_sum fun j _ ↦ excess_le_increments s j hz

end ProphetSeparation.Calibration

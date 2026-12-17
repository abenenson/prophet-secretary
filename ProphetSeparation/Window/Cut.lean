module

public import ProphetSeparation.Window.Named
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cutting the finite list of types

Order types by value, using identity only to break ties. The mass of
one boundary type is at most one, including when many identities have
the same value. Both the closed and strict cut are useful.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Window

open Date
open Clock (value branch)
open MeasureTheory Finset
open Set (Icc Ico Ioc Ioo Ici Ioi uIcc)
open scoped Topology

variable {n : ℕ}

abbrev Key (n : ℕ) := ℝ ×ₗ Fin n

def key (i : Fin n) (v : ℝ) : Key n := toLex (v, i)

variable (I : Instance n) (z : Key n)

/-- All scores appearing in the finite table. -/
def keys : Finset (Key n) := univ.biUnion fun i ↦ (I i).support.image (key i)

def closedHit (i : Fin n) (v : ℝ) : ℝ := if z ≤ key i v then 1 else 0

def strictHit (i : Fin n) (v : ℝ) : ℝ := if z < key i v then 1 else 0

theorem key_mem (i : Fin n) {v : ℝ} (hv : v ∈ (I i).support) : key i v ∈ keys I := by
  exact mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem (key i) hv⟩

theorem keys_nonempty (hn : 0 < n) : (keys I).Nonempty := by
  let i : Fin n := ⟨0,hn⟩
  have he : (I i).support.Nonempty := by
    by_contra! he
    have h := (I i).total
    simp [he] at h
  obtain ⟨v,hv⟩ := he
  exact ⟨_, key_mem I i hv⟩

theorem closed_mem (i : Fin n) (v : ℝ) :
    closedHit z i v ∈ Icc (0 : ℝ) 1 := by
  unfold closedHit
  split <;> norm_num

theorem amount_one : amount I (fun _ _ ↦ 1) = n := by
  simp [amount, mean_const]

theorem amount_le_n (f : Fin n → ℝ → ℝ) (hf : ∀ i v, f i v ≤ 1) :
    amount I f ≤ n := by
  rw [← amount_one I]
  exact amount_mono I fun i v _ ↦ hf i v

theorem boundary : amount I (closedHit z) ≤ amount I (strictHit z) + 1 := by
  let j := (ofLex z).2
  have he (i) : (I i).mean (closedHit z i) ≤
      (I i).mean (strictHit z i) + (if i = j then 1 else 0) := by
    rw [← mean_const (I i) (if i = j then 1 else 0), ← mean_add]
    refine mean_mono _ fun v _ ↦ ?_
    unfold closedHit strictHit
    have hh (h : z = key i v) : i = j := by simp [j,h,key]
    split_ifs <;> grind
  have ht := sum_le_sum (s := univ) fun i _ ↦ he i
  simpa only [amount, sum_add_distrib, sum_ite_eq', mem_univ, ite_true] using ht

/-- The desired mass lies between the strict and closed cuts. -/
theorem cut (hn : 0 < n) {q : ℝ} (hq : 0 ≤ q) :
    ∃ k ∈ keys I, amount I (strictHit k) ≤ min q n ∧ min q n ≤ amount I (closedHit k) := by
  let K := keys I
  let L := K.filter fun k ↦ min q (n : ℝ) ≤ amount I (closedHit k)
  have h : L.Nonempty := by
    let k := K.min' (keys_nonempty I hn)
    have he : amount I (closedHit k) = n := by
      rw [← amount_one I]
      exact amount_congr I fun i v hv ↦ ite_eq_left (min'_le K _ (key_mem I i hv))
    exact ⟨k, mem_filter.mpr ⟨min'_mem K _, he.symm ▸ min_le_right _ _⟩⟩
  let k := L.max' h
  obtain ⟨hk,hk'⟩ := mem_filter.mp (show k ∈ L from max'_mem _ _)
  refine ⟨k,hk,?_,hk'⟩
  let B := K.filter fun b ↦ k < b
  rcases B.eq_empty_or_nonempty with hb | hb
  · have he : amount I (strictHit k) = amount I (fun _ _ ↦ 0) := by
      refine amount_congr I fun i v hv ↦ ite_eq_right (fun hlt ↦ ?_)
      have hx : key i v ∈ B := mem_filter.mpr ⟨key_mem I i hv, hlt⟩
      simp [hb] at hx
    rw [he]
    simpa [amount, mean_const] using (le_min hq (Nat.cast_nonneg n))
  let b := B.min' hb
  obtain ⟨hb',hkb⟩ := mem_filter.mp (show b ∈ B from min'_mem _ _)
  by_contra! ha
  have he : amount I (strictHit k) ≤ amount I (closedHit b) := by
    refine amount_mono I fun i v hv ↦ ?_
    rw [strictHit]
    split
    · rename_i ht
      have hi : b ≤ key i v := min'_le B _ (mem_filter.mpr ⟨key_mem I i hv,ht⟩)
      rw [closedHit, ite_eq_left hi]
    exact (closed_mem _ _ _).1
  exact hkb.not_ge (le_max' L b (mem_filter.mpr ⟨hb',ha.le.trans he⟩))

/-- An offline selector using a fixed order to resolve ties. -/
def Ranked (w : Selector n) : Prop :=
  ∀ (x : Fin n → ℝ) (i : Fin n), key i (x i) ≤ key (w x) (x (w x))

theorem ranked_exists (hn : 0 < n) : ∃ w : Selector n, Ranked w := by
  have he : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  choose w _ hw using fun (x : Fin n → ℝ) ↦ exists_mem_eq_sup' he (fun i ↦ key i (x i))
  exact ⟨w, fun x i ↦ (le_sup' (fun j ↦ key j (x j)) (mem_univ i)).trans_eq (hw x)⟩

theorem ranked_best {w : Selector n} (hw : Ranked w) (x : Fin n → ℝ) : x (w x) = best x := by
  rw [best, dite_eq_left ⟨w x, mem_univ _⟩]
  exact le_antisymm (le_sup' x (mem_univ _)) (sup'_le _ _ fun i _ ↦
    Prod.Lex.monotone_fst _ _ (hw x i))

theorem ranked_optimal {w : Selector n} (hw : Ranked w) :
    amount I (fun i v ↦ choiceProb I w i v * v) = prophet I := by
  rw [amount, choice_transfer I w univ (fun _ v ↦ v), prophet]
  exact congrArg (joint I) (funext fun x ↦ by rw [ite_eq_left (mem_univ _), ranked_best hw x])

end ProphetSeparation.Window

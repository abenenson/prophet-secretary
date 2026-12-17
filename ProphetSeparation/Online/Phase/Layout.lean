module

public import ProphetSeparation.Online.Phase.Schedule
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace ProphetSeparation.Online
open Finset PolyMemory
open scoped BigOperators

namespace Phase


namespace Market
variable {n p : ℕ} {η : ℝ} (m : Market n) (a : Accuracy η)

abbrev Label (η : ℝ) := Profile.Name (depth η) (alphabet η)
abbrev Bin (η : ℝ) := Fin (2*depth η)

def grid (r : ℕ) : Profile.Grid (depth η) (alphabet η) where
  z j := m.floorAt (left n (r+1)) (tests η) j
  h j := pitch η j
  B := ceiling η
  hz _ := (m.price_mem _).1
  hp _ := a.pitch_pos _
  top _ := a.top _
  size := by unfold alphabet;omega

def label (r : ℕ) : Fin n → Label η := (m.grid a r).name ∘ m.G
def bin (r : ℕ) (d : Bin η) := Profile.bucket (m.label a r) d
def load (r : ℕ) (d : Bin η) : ℝ := (left n r:ℝ)/n*(m.bin a r d).card
def cap (r : ℕ) (d : Bin η) := ⌈4*m.load a r d + 2*tests η⌉₊
def fits (r : ℕ) := Profile.fits (m.label a r) (m.cap a r)

theorem label_range (r i) :
    (m.grid a r).weight (m.G i) < 2^(2*depth η) := by
  apply Nat.cast_lt (α := ℝ) |>.mp
  unfold Profile.Grid.weight
  rw [Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat]
  refine lt_of_le_of_lt ?_ a.packable
  let x := 4*((depth η:ℝ)+1)/tolerance η
  have hh (j : Fin (depth η)) (_ : j ∈ univ) :
      (⌊m.G i ((m.grid a r).z j) / (m.grid a r).h j⌋₊:ℝ) ≤ x := by
    have h := m.G_mem i ((m.grid a r).hz j)
    exact (Nat.floor_le (div_nonneg h.1 ((m.grid a r).hp j).le)).trans
      ((div_le_div_of_nonneg_right h.2 ((m.grid a r).hp j).le).trans (a.cuts j))
  exact (sum_le_sum hh).trans_eq (by simp [x])

theorem label_close (r j : ℕ) (hj : j < depth η) :
    m.close (m.label a r) (m.floorAt (left n (r+1)) (tests η) j) (ceiling η)
      (tolerance η*2^j/(depth η+1:ℝ)) := by
  intro i l he x hx
  have hp : 0 ≤ x := (m.price_mem _).1.trans hx.1
  refine ((m.grid a r).approx (m.label_range a r i) (m.anti i) (m.anti l) (m.mono l)
    ⟨j,hj⟩ hx (m.G_mem l hp).1 he).trans ?_
  change 2*pitch η j ≤ _
  have := a.tol
  unfold pitch
  field_simp
  linarith [show 0 ≤ tolerance η*2^j by positivity]

theorem label_bands (r) : m.bands (m.label a r) (left n (r+1)) (depth η) (tests η)
    (tolerance η) := by
  intro j hj i l he x hx
  exact m.label_close a r j hj i l he x
    ⟨hx.1,hx.2.trans (by unfold ceiling;linarith [Nat.cast_nonneg (α := ℝ) (phaseLimit η)])⟩

theorem load_nn (r d) : 0 ≤ m.load a r d := by unfold load;positivity

theorem load_limit (s : Schedule η n p) :
    ∑ r : Fin p, ∑ d, m.load a r d * 2^d.val ≤ massLimit η := by
  let f (r j : ℕ) := (left n r:ℝ)/n*
    m.total (m.floorAt (left n (r+1)) (tests η) j)/pitch η j
  have he (r : Fin p) (_ : r ∈ univ) :
      ∑ d, m.load a r d * 2^d.val ≤ ∑ j : Fin (depth η), f r j := by
    have hu := Profile.weighted (m.grid a r) m.G
    have hh := Nat.cast_le (α := ℝ) |>.mpr hu
    push_cast at hh
    unfold load bin label
    simp only [mul_assoc,← mul_sum]
    refine (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ (left n r:ℝ)/n)).trans ?_
    simp only [Profile.Grid.weight,Nat.cast_sum]
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    unfold f total
    rw [mul_div_assoc,sum_div]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) (by positivity)
    exact Nat.floor_le (div_nonneg (m.G_mem i ((m.grid a r).hz j)).1 ((m.grid a r).hp j).le)
  let u := 72*(tests η:ℝ)*(depth η+1:ℝ)/tolerance η
  have hi (j : Fin (depth η)) (_ : j ∈ univ) : ∑ r : Fin p, f r j ≤ u := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ f r j)]
    unfold f
    rw [← sum_div]
    refine (div_le_div_of_nonneg_right (m.geometric s (by linarith [tests_ge η]) j)
      (a.pitch_pos j).le).trans_eq ?_
    have := a.tol
    unfold u pitch
    field_simp
    ring
  refine (sum_le_sum he).trans ?_
  rw [sum_comm]
  refine (sum_le_sum hi).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold massLimit
  refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
  unfold u; ring


theorem small_bin (s : Schedule η n p) (r : Fin p) (d : Bin η) :
    (m.bin a r d).card + 3 ≤ 2^nameBits η := by
  have hp := (s.active r r.isLt)
  have hn := (show 0 < left n r by omega).trans_le (left_le n r)
  have h : m.load a r d ≤ massLimit η := by
    refine le_trans ?_ (m.load_limit a s)
    have hh (r : Fin p) d := mul_nonneg (m.load_nn a r d)
      (show (0:ℝ) ≤ 2^d.val by positivity)
    have h1 := single_le_sum (s := univ) (fun j _ ↦ hh r j) (mem_univ d)
    exact (le_mul_of_one_le_right (m.load_nn a r d)
      (one_le_pow₀ (by norm_num))).trans
        (h1.trans (single_le_sum (fun i _ ↦ sum_nonneg fun j _ ↦ hh i j) (mem_univ r)))
  have hu : (m.bin a r d).card ≤ 2^phaseLimit η * massLimit η := by
    have h' : (left n r:ℝ)*(m.bin a r d).card ≤ massLimit η * (n:ℝ) := by
      rwa [load,div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ)<n)] at h
    have hh : left n r * (m.bin a r d).card ≤ massLimit η*n := by exact_mod_cast h'
    apply Nat.le_of_mul_le_mul_left _ (show 0 < left n r by omega)
    exact hh.trans ((Nat.mul_le_mul_left _ (s.long r r.isLt)).trans_eq (by ring))
  rw [nameBits,pow_add]
  refine le_trans ?_ (Nat.mul_le_mul_left _
    (Nat.le_pow_clog (by decide : 1 < 2) (massLimit η+2)))
  rw [mul_add]
  have h2 : 2 ≤ 2^phaseLimit η :=
    Nat.le_self_pow (by unfold phaseLimit; omega) _
  omega

theorem registry (s : Schedule η n p) :
    ∃ R : Record (Fin n) (recordBits η), ∀ {S U : Finset (Fin n)}, S.card = U.card →
      R.key S = R.key U → ∀ r < p, (m.fits a r S ↔ m.fits a r U) ∧
        (m.fits a r S → Sparse.counts (m.label a r) S = Sparse.counts (m.label a r) U) := by
  have hs : Fintype.card (Fin p) ≤ phaseLimit η := by simpa using s.size
  have hk (r : Fin p) d : (m.cap a r d:ℝ) ≤ 4*m.load a r d + 2*tests η + 1 :=
    (Nat.ceil_lt_add_one (add_nonneg (mul_nonneg (by norm_num) (m.load_nn a r d))
      (by positivity))).le
  obtain ⟨R,hR⟩ := Profile.memory (fun r : Fin p ↦ m.label a r)
    (fun r ↦ m.cap a r) hs (m.small_bin a s) (fun r ↦ m.load a r)
    (fun r ↦ m.load_nn a r) hk (m.load_limit a s)
  exact ⟨R,fun hc he r hr ↦ hR hc he ⟨r,hr⟩⟩

theorem erase_fits {r : ℕ} {S : Finset (Fin n)} (h : m.fits a r S) (i) :
    m.fits a r (S.erase i) :=
  fun d ↦ (card_le_card (inter_subset_inter_right (erase_subset _ _))).trans (h d)

open scoped Classical in
theorem rare (s : Schedule η n p) {r : ℕ} (hr : r < p) :
    (𝔼 S ∈ slice (Fin n) (left n r), if m.fits a r S then (0:ℝ) else 1) ≤ tiny (depth η) := by
  have hn := (lt_of_lt_of_le (by decide : 0 < 2) (s.active r hr)).trans_le (left_le n r)
  let f (d : Bin η) (S : Finset (Fin n)) :=
    if (S ∩ m.bin a r d).card ≤ m.cap a r d then (0:ℝ) else 1
  have he (d : Bin η) :
      (𝔼 S ∈ slice (Fin n) (left n r), f d S) ≤ Real.exp (1-(tests η:ℝ)/8) := by
    apply le_trans (overflow (P := univ) (A := m.bin a r d) (K := m.cap a r d)
      (T := tests η) (card_pos.mp (by simpa))
      (by simpa using left_le n r) (subset_univ _) ?_)
    · apply Real.exp_le_exp.mpr;linarith [tests_ge η]
    · rw [card_univ,Fintype.card_fin]
      exact Nat.le_ceil _
  refine le_trans (expect_le_expect (g := fun S ↦ ∑ d, f d S) ?_) ?_
  · intro S _
    have h (d : Bin η) (_ : d ∈ univ) : 0 ≤ f d S := by unfold f;split <;> simp
    split
    · exact sum_nonneg h
    next hh =>
      unfold fits Profile.fits at hh
      push Not at hh
      obtain ⟨d,hd⟩ := hh
      exact le_trans (le_of_eq (by unfold f bin;rw [ite_eq_right hd.not_ge]))
        (single_le_sum h (mem_univ d))
  · rw [expect_sum_comm]
    refine (sum_le_sum (fun d _ ↦ he d)).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact union_tiny (tests_eq η).ge

end Market

end Phase

end ProphetSeparation.Online

module

public import ProphetSeparation.PolyMemory.Separation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced query instances

Equal-sized sets of surviving anchors code separated continuation prices. A common
probe samples the grid in each price row, and the data marks sit above their own row.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.PolyMemory

open Finset

variable {n k m L t z : ℕ}

/-- Binary code of a set of anchor indices. -/
def code (s : Finset (Fin k)) := ∑ i ∈ s, 2^i.val

private lemma code_lt (s : Finset (Fin k)) (d : ℕ) (hd : ∀ i ∈ s, i.val < d) :
    code s < 2^d := by
  have e : (∑ j ∈ range d, (2:ℕ)^j) + 1 = 2^d := by
    clear hd
    induction d with
    | zero => simp
    | succ d ih => rw [sum_range_succ,pow_succ]; omega
  have h : s.image Fin.val ⊆ range d := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact mem_range.mpr (hd i hi)
  have hl := sum_le_sum_of_subset h (f := fun j ↦ (2:ℕ)^j)
  rw [sum_image (fun _ _ _ _ ↦ Fin.ext)] at hl
  unfold code
  omega

private lemma code_inj : Function.Injective (code (k := k)) := by
  suffices ∀ d : ℕ, ∀ s t : Finset (Fin k), (∀ i ∈ s ∪ t, i.val < d) →
      code s = code t → s = t from fun s t ↦ this k s t (fun i _ ↦ i.isLt)
  intro d
  induction d with
  | zero =>
    intro s t h _
    ext i
    specialize h i
    simp at h
    tauto
  | succ d ih =>
    intro s t h he
    by_cases hd : d < k
    · let x : Fin k := ⟨d,hd⟩
      have lt (i) (hi : i ∈ s.erase x ∪ t.erase x) : i.val < d := by
        simp only [mem_union,mem_erase] at hi
        have hn : i ≠ x := by tauto
        have hv : i.val ≠ d := fun e ↦ hn (Fin.ext e)
        have hh := h i (mem_union.mpr (by tauto))
        omega
      have aux (u : Finset (Fin k)) (hu : x ∈ u) : code u = 2^d + code (u.erase x) :=
        (add_sum_erase u (fun i ↦ (2:ℕ)^i.val) hu).symm
      have hs := code_lt (s.erase x) d fun i hi ↦ lt i (mem_union_left _ hi)
      have ht := code_lt (t.erase x) d fun i hi ↦ lt i (mem_union_right _ hi)
      by_cases h1 : x ∈ s <;> by_cases h2 : x ∈ t
      · rw [aux s h1, aux t h2] at he
        rw [← insert_erase h1, ih _ _ lt (Nat.add_left_cancel he), insert_erase h2]
      · rw [aux s h1] at he
        rw [erase_eq_of_notMem h2] at ht
        omega
      · rw [aux t h2] at he
        rw [erase_eq_of_notMem h1] at hs
        omega
      · simpa [h1,h2] using ih _ _ lt (by simpa [h1,h2])
    · exact ih _ _ (fun i _ ↦ by omega) he

/-- A balanced codebook with prices in strictly increasing order. -/
structure Book (m k t : ℕ) where
  W : Fin m → Finset (Fin k)
  size : ∀ i, (W i).card = t
  sorted : StrictMono fun i ↦ code (W i)

/-- Order the balanced words by their binary codes and keep the first `m`. -/
theorem book_exists (h : m ≤ k.choose t) : Nonempty (Book m k t) := by
  let S := (univ : Finset (Fin k)).powersetCard t
  let P := S.image code
  have hc : P.card = k.choose t := by
    rw [show P = S.image code from rfl, card_image_of_injective _ code_inj]
    simp [S,card_powersetCard]
  let f : Fin m → ℕ := fun i ↦ P.orderEmbOfFin hc (Fin.castLE h i)
  have hmem (i : Fin m) : ∃ s ∈ S, code s = f i :=
    mem_image.mp (P.orderEmbOfFin_mem hc (Fin.castLE h i))
  choose W hw he using hmem
  refine ⟨W,fun i ↦ (mem_powersetCard.mp (hw i)).2,?_⟩
  intro i j hij
  dsimp only
  rw [he, he]
  exact (P.orderEmbOfFin hc).strictMono (show Fin.castLE h i < Fin.castLE h j from hij)

/-- Arithmetic parameters and the label enumeration of a balanced instance. -/
structure Design (n k m L t z : ℕ) extends Book m k t where
  even : k = 2*t
  ht : 0 < t
  hm : 0 < m
  hL : 0 < L
  label : Option (Fin k ⊕ (Fin m × Fin L × Bool) ⊕ Fin z) ≃ Fin n

/-- Assemble the required label budget, including arbitrary zero padding. -/
theorem design_exists (hk : k = 2*t) (ht : 0 < t) (hm : 0 < m) (hL : 0 < L)
    (h : m ≤ k.choose t) (z : ℕ) : Nonempty (Design (2*m*L+k+1+z) k m L t z) := by
  obtain ⟨b⟩ := book_exists h
  refine ⟨b,hk,ht,hm,hL,Fintype.equivOfCardEq ?_⟩
  simp [Fintype.card_option]
  ring

namespace Design

variable (B : Design n k m L t z)

/-- Number of bit words. -/
def M (k : ℕ) := 2^k

/-- Common denominator of data prices. -/
def Q (k : ℕ) := 10^6*k*M k

/-- Number of intervals in each row. -/
def R (k m L : ℕ) := 10^5*k^2*M k*m*L

/-- Data success probability. -/
def rate (k m L : ℕ) := 1 / (10^5*k*(M k : ℝ)*m*L)

/-- Width of a single grid step. -/
def mesh (k m L : ℕ) := rate k m L / (10^5*k^2*(M k : ℝ))

/-- Base of anchor failure probabilities. -/
def u (k : ℕ) := 1 - 1 / (100*k*(M k : ℝ))

/-- Exponent for an anchor. -/
def exponent (i : Fin k) := 2*M k + 2^i.val

/-- Probability of a unit offer at this anchor. -/
def success (i : Fin k) := 1 - u k ^ exponent i

/-- Starting price in a probe row. -/
def x (i : Fin m) := 1 - u k ^ (k*M k + code (B.W i))

/-- Integer numerator of a data mark. -/
def num (i : Fin m) : ℕ := ⌊Q k * B.x i⌋₊ + 1000

/-- Data mark for a group. -/
def v (i : Fin m) := B.num i / (Q k : ℝ)

/-- Offer in one row and column of the probe grid. -/
def grid (i : Fin m) (s : ℕ) := B.x i + s * mesh k m L

include B in
theorem hk : 2 ≤ k := by
  have := B.even
  have := B.ht
  omega

private lemma Mpos : 0 < M k := by unfold M; positivity

theorem Qbound (hk : 2 ≤ k) : (10^6:ℝ) ≤ Q k := by
  have h : 10^6 ≤ Q k :=
    le_trans (Nat.le_mul_of_pos_right (10^6) (show 0 < k by omega))
      (Nat.le_mul_of_pos_right _ Mpos)
  exact_mod_cast h

theorem Qpos (hk : 2 ≤ k) : (0 : ℝ) < Q k := lt_of_lt_of_le (by norm_num) (Qbound hk)

theorem rate_pos (hk : 2 ≤ k) (hm : 0 < m) (hL : 0 < L) : 0 < rate k m L := by
  have := Mpos (k := k)
  unfold rate
  positivity

theorem mesh_pos (hk : 2 ≤ k) (hm : 0 < m) (hL : 0 < L) : 0 < mesh k m L := by
  have := Mpos (k := k)
  have := rate_pos hk hm hL
  unfold mesh
  positivity

theorem row_width (hk : 2 ≤ k) (hm : 0 < m) (hL : 0 < L) :
    (R k m L : ℝ) * mesh k m L = 10 / Q k := by
  have := Mpos (k := k)
  unfold R mesh rate Q
  push_cast
  field_simp
  ring

theorem load_eq (hk : 2 ≤ k) (hm : 0 < m) (hL : 0 < L) :
    (m:ℝ)*L*rate k m L = 10 / Q k := by
  have := Mpos (k := k)
  unfold rate Q
  push_cast
  field_simp
  ring

private lemma u_eq (hk : 2 ≤ k) : u k = 1 - 10000 / Q k := by
  have := Mpos (k := k)
  unfold u Q
  push_cast
  field_simp
  ring

theorem u_mem (hk : 2 ≤ k) : u k ∈ Set.Icc (0:ℝ) 1 := by
  rw [u_eq hk]
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ (Qpos hk)).mpr (by linarith [Qbound hk])),
    sub_le_self _ (by positivity)⟩

/-- All anchor failures retain a constant probability. -/
theorem failure_bound (hk : 2 ≤ k) {w : ℕ} (hw : w ≤ 3*k*M k) :
    (97:ℝ)/100 ≤ u k ^ w := by
  have hM := Mpos (k := k)
  have h := one_add_mul_le_pow
    (show (-2:ℝ) ≤ -(1 / (100*k*(M k : ℝ))) from by
      have hu := (u_mem hk).1
      unfold u at hu
      linarith) w
  rw [← sub_eq_add_neg] at h
  refine le_trans ?_ h
  have hw' : (w:ℝ) ≤ 3*k*M k := by exact_mod_cast hw
  field_simp
  linarith

private lemma word_bound (i : Fin m) : k*M k + code (B.W i) ≤ 3*k*M k := by
  have hc : code (B.W i) < M k := code_lt _ _ (fun j _ ↦ j.isLt)
  have := Nat.le_mul_of_pos_left (M k) (by have := B.hk; omega : 0 < k)
  rw [mul_assoc]
  omega

theorem x_bounds (i : Fin m) : B.x i ∈ Set.Icc (0:ℝ) (3/100) := by
  obtain ⟨h0,h1⟩ := u_mem B.hk
  exact ⟨sub_nonneg.mpr (pow_le_one₀ h0 h1),by
    unfold x
    linarith [failure_bound B.hk (B.word_bound i)]⟩

private lemma price_gap (hk : 2 ≤ k) {w d : ℕ} (hw : w < d) (hd : d ≤ 3*k*M k) :
    1-u k^w + 5000 / Q k ≤ 1-u k^d := by
  have he := pow_le_pow_of_le_one (u_mem hk).1 (u_mem hk).2 hw
  rw [pow_succ, u_eq hk] at he
  have hl := failure_bound hk (hw.le.trans hd)
  have hq := Qpos hk
  have hmul := mul_le_mul_of_nonneg_right hl (show (0:ℝ) ≤ 10000 / Q k by positivity)
  rw [u_eq hk]
  rw [u_eq hk] at hmul
  simp only [div_eq_mul_inv] at he hmul ⊢
  linarith [inv_pos.mpr hq]

/-- Distinct price rows are separated by much more than one row width. -/
theorem separated {i j : Fin m} (h : i < j) : B.x i + 5000 / Q k ≤ B.x j :=
  price_gap B.hk (Nat.add_lt_add_left (B.sorted h) _) (B.word_bound j)

/-- Rounding leaves a uniform margin above the corresponding query. -/
theorem data_gap (i : Fin m) :
    B.x i + 999 / Q k ≤ B.v i ∧ B.v i ≤ B.x i + 1000 / Q k := by
  have hp := Qpos B.hk
  have hv := (B.x_bounds i).1
  have h1 := Nat.floor_le (mul_nonneg hp.le hv)
  have h2 := Nat.lt_floor_add_one ((Q k : ℝ)*B.x i)
  unfold v num
  generalize ⌊(Q k : ℝ) * B.x i⌋₊ = a at *
  push_cast
  constructor <;> field_simp <;> linarith

theorem v_mem (i : Fin m) : B.v i ∈ Set.Icc (0:ℝ) 1 := by
  have hp := Qpos B.hk
  have e : (1000:ℝ) / Q k ≤ 1/10 := (div_le_iff₀ hp).mpr (by linarith [Qbound B.hk])
  exact ⟨(by unfold v; positivity),by linarith [(B.data_gap i).2,(B.x_bounds i).2]⟩

theorem grid_mem (i : Fin m) (s : ℕ) (hs : s ∈ range (R k m L+1)) :
    B.grid i s ∈ Set.Icc (0:ℝ) 1 := by
  have hle : (s:ℝ) ≤ R k m L := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hs)
  have hw := mul_le_mul_of_nonneg_right hle (mesh_pos B.hk B.hm B.hL).le
  rw [row_width B.hk B.hm B.hL] at hw
  have hq := Qpos B.hk
  have e : (10:ℝ) / Q k ≤ 1/10 := (div_le_iff₀ hq).mpr (by linarith [Qbound B.hk])
  unfold grid
  exact ⟨add_nonneg (B.x_bounds i).1
    (mul_nonneg (by positivity) (mesh_pos B.hk B.hm B.hL).le),
    by linarith [(B.x_bounds i).2]⟩

theorem rate_le (hk : 2 ≤ k) (hm : 0 < m) (hL : 0 < L) : rate k m L ≤ 1 := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hL
  refine le_trans (le_mul_of_one_le_left (rate_pos hk hm hL).le (one_le_mul_of_one_le_of_one_le
    hm' hl')) ?_
  rw [load_eq hk hm hL]
  exact (div_le_iff₀ (Qpos hk)).mpr (by linarith [Qbound hk])

/-- Total failure exponent of a query. -/
theorem word_exp (i : Fin m) :
    (∑ j ∈ B.W i, exponent j) = k*M k + code (B.W i) := by
  simp only [exponent, sum_add_distrib, sum_const, smul_eq_mul, B.size, code]
  rw [← mul_assoc, mul_comm t, ← B.even]

/-- After any anchor is lost, the price drops below every row. -/
theorem proper_gap (i j : Fin m) {S : Finset (Fin k)} (hs : S ⊂ B.W i) :
    1 - u k ^ (∑ l ∈ S, exponent l) + 5000 / Q k ≤ B.x j := by
  apply price_gap B.hk _ (B.word_bound j)
  have hcard := card_lt_card hs
  rw [B.size] at hcard
  have hc : code S < M k := code_lt _ _ (fun l _ ↦ l.isLt)
  have hd := Nat.mul_le_mul_right (2*M k) hcard
  rw [Nat.succ_eq_add_one, add_mul, one_mul, ← mul_assoc t 2, mul_comm t 2, ← B.even] at hd
  simp only [exponent, sum_add_distrib, sum_const, smul_eq_mul]
  unfold code at hc
  omega

/-- Group equal offers in a finite list of outcomes. -/
def tickets {α : Type*} (T : Finset α) (v p : α → ℝ)
    (hv : ∀ i ∈ T, 0 ≤ v i) (hp : ∀ i ∈ T, 0 ≤ p i) (ht : ∑ i ∈ T, p i = 1) : Law where
  support := T.image v
  mass x := ∑ i ∈ T with v i = x, p i
  value_nonneg x hx := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hv i hi
  mass_nonneg _ _ := sum_nonneg fun i hi ↦ hp i (mem_filter.mp hi).1
  total := by rw [sum_fiberwise_of_maps_to (fun _ ↦ mem_image_of_mem v),ht]

private lemma tickets_mean {α : Type*} (T : Finset α) (v p : α → ℝ)
    (hv hp ht) (f : ℝ → ℝ) :
    (tickets T v p hv hp ht).mean f = ∑ i ∈ T, p i * f (v i) := by
  unfold Law.mean tickets
  dsimp only
  rw [← sum_fiberwise_of_maps_to (fun _ ↦ mem_image_of_mem v) (fun i ↦ p i * f (v i))]
  exact sum_congr rfl fun x _ ↦ by
    rw [sum_mul]
    exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]

/-- Finite supports and masses use rational numbers only. -/
def rationalUnit (J : Law) : Prop :=
  ∀ x ∈ J.support, x ≤ 1 ∧ (∃ q : ℚ, x = q) ∧ ∃ q : ℚ, J.mass x = q

private lemma tickets_rat {α : Type*} (T : Finset α) (v p : α → ℝ)
    (hv hp ht) (h1 : ∀ i ∈ T, v i ≤ 1)
    (h2 : ∀ i, ∃ q : ℚ, v i = q) (h3 : ∀ i, ∃ q : ℚ, p i = q) :
    rationalUnit (tickets T v p hv hp ht) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  choose r hr using h3
  refine ⟨h1 i hi, h2 i, ∑ j ∈ T with v j = v i, r j, ?_⟩
  simp only [tickets,hr]
  exact (map_sum (Rat.castHom ℝ) r _).symm

/-- A binary law whose failed draw is zero. -/
def coin (p v : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (hv : 0 ≤ v) : Law :=
  tickets univ (fun b : Bool ↦ if b then v else 0) (fun b ↦ if b then p else 1-p)
    (fun b _ ↦ by cases b <;> simp [hv])
    (fun b _ ↦ by cases b <;> simp [hp.1,hp.2])
    (by simp)

theorem coin_mean (p v : ℝ) (hp hv) (f : ℝ → ℝ) :
    (coin p v hp hv).mean f = p * f v + (1-p) * f 0 := by
  rw [coin,tickets_mean]
  simp

theorem coin_failure (p v : ℝ) (hp hv) :
    0 ∈ (coin p v hp hv).support ∧ 1-p ≤ (coin p v hp hv).mass 0 := by
  constructor
  · exact mem_image.mpr ⟨false,mem_univ _,rfl⟩
  · unfold coin tickets
    dsimp only
    refine le_trans (b := if false = true then p else 1-p) le_rfl ?_
    exact single_le_sum (f := fun b : Bool ↦ if b then p else 1-p)
      (fun b _ ↦ by cases b <;> simp [hp.1,hp.2]) (mem_filter.mpr ⟨mem_univ false,rfl⟩)

private lemma coin_rat {p v : ℝ} (hp hv) (hv' : v ≤ 1)
    (rp : ∃ q : ℚ, p = q) (rv : ∃ q : ℚ, v = q) : rationalUnit (coin p v hp hv) := by
  obtain ⟨q,rfl⟩ := rp
  obtain ⟨r,rfl⟩ := rv
  refine tickets_rat _ _ _ _ _ _ (fun b _ ↦ by cases b <;> simp [hv']) ?_ ?_
  · intro b
    exact ⟨if b then r else 0,by cases b <;> simp⟩
  · intro b
    exact ⟨if b then q else 1-q,by cases b <;> simp⟩

private lemma denom_pos (hm : 0 < m) (R : ℕ) : 0 < (m * (R+1) : ℝ) := by positivity

/-- Uniform distribution on the rows and columns of the probe grid. -/
def probeLaw : Law :=
  tickets (univ ×ˢ range (R k m L+1)) (fun ij ↦ B.grid ij.1 ij.2)
    (fun _ ↦ 1/(m * (R k m L + 1) : ℝ))
    (fun ij hij ↦ (B.grid_mem _ _ (mem_product.mp hij).2).1)
    (fun _ _ ↦ by positivity)
    (by
      rw [sum_const,nsmul_eq_mul,card_product,card_range,card_univ,Fintype.card_fin]
      push_cast
      rw [mul_one_div, div_self (denom_pos B.hm _).ne'])

theorem probe_mean (f : ℝ → ℝ) :
    B.probeLaw.mean f =
      (∑ i, ∑ s ∈ range (R k m L + 1), f (B.x i + s*mesh k m L)) /
        (m * (R k m L+1) : ℝ) := by
  rw [probeLaw,tickets_mean,sum_product]
  simp only [grid, ← mul_sum, div_eq_inv_mul,mul_one]

private lemma probe_rat : rationalUnit B.probeLaw := by
  unfold probeLaw
  refine tickets_rat _ _ _ _ _ _ (fun ij hij ↦ (B.grid_mem _ _ (mem_product.mp hij).2).2)
    ?_ ?_
  · rintro ⟨i,s⟩
    refine ⟨1 - (1 - 1 / (100*k*(M k : ℚ))) ^ (k*M k + code (B.W i)) +
      s * (1 / (10^5*k*(M k : ℚ)*m*L) / (10^5*k^2*(M k : ℚ))),?_⟩
    simp [grid,x,u,mesh,rate]
  · exact fun _ ↦ ⟨1 / (m * (R k m L + 1) : ℚ),by push_cast; rfl⟩

theorem success_mem (hk : 2 ≤ k) (j : Fin k) : success j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (pow_le_one₀ (u_mem hk).1 (u_mem hk).2),
    sub_le_self _ (pow_nonneg (u_mem hk).1 _)⟩

/-- One law for all padding and dummies. -/
def blankLaw : Law := coin 0 0 ⟨le_rfl,zero_le_one⟩ le_rfl

/-- Each anchor pays one on success. -/
def anchorLaw (hk : 2 ≤ k) (j : Fin k) :=
  coin (success j) 1 (success_mem hk j) zero_le_one

/-- All data endpoints in the same group have the same law. -/
def dataLaw (i : Fin m) :=
  coin (rate k m L) (B.v i) ⟨(rate_pos B.hk B.hm B.hL).le, rate_le B.hk B.hm B.hL⟩
    (B.v_mem i).1

/-- The instance is fixed before the controller is chosen. -/
def game (i : Fin n) : Law :=
  match B.label.symm i with
  | none => B.probeLaw
  | some (.inl j) => anchorLaw B.hk j
  | some (.inr (.inl (g,_,true))) => B.dataLaw g
  | _ => blankLaw

/-- Rational supports and probabilities, and all rewards at most one. -/
theorem rational_game (i : Fin n) : rationalUnit (B.game i) := by
  have hz : rationalUnit blankLaw :=
    coin_rat _ _ zero_le_one ⟨0,by simp⟩ ⟨0,by simp⟩
  rw [game]
  split
  · exact B.probe_rat
  next j _ =>
    exact coin_rat _ _ le_rfl
      ⟨1-(1-1/(100*k*(M k : ℚ)))^exponent j, by simp [success,u]⟩ ⟨1,by simp⟩
  next g _ _ =>
    exact coin_rat _ _ (B.v_mem g).2
      ⟨1/(10^5*k*(M k : ℚ)*m*L),by simp [rate]⟩
      ⟨B.num g / (Q k : ℚ),by simp [v]⟩
  · exact hz

/-- The dummies and all additional padding share the same zero law. -/
theorem law_count : (Set.range B.game).ncard ≤ m+k+2 := by
  let f : Option (Option (Fin m ⊕ Fin k)) → Law
    | none => B.probeLaw
    | some none => blankLaw
    | some (some (.inl g)) => B.dataLaw g
    | some (some (.inr j)) => anchorLaw B.hk j
  have hs : Set.range B.game ⊆ Set.range f := by
    rintro _ ⟨i,rfl⟩
    rw [game]
    split
    · exact ⟨none,rfl⟩
    next j _ => exact ⟨some (some (.inr j)),rfl⟩
    next g _ _ => exact ⟨some (some (.inl g)),rfl⟩
    · exact ⟨some none,rfl⟩
  rw [← Set.image_univ (f := f)] at hs
  refine (Set.ncard_le_ncard hs (Set.finite_univ.image f)).trans ?_
  refine le_trans (Set.ncard_image_le (Set.finite_univ)) ?_
  simp [Set.ncard_univ,Nat.card_eq_fintype_card]

/-- Probe label. -/
def probe := B.label none

/-- Anchor labels. -/
def anchor : Fin k ↪ Fin n :=
  ⟨fun j ↦ B.label (some (.inl j)),fun _ _ h ↦ Sum.inl.inj (Option.some.inj
    (B.label.injective h))⟩

/-- Data and dummy pairs, with `true` for the data endpoint. -/
def pair : (Fin m × Fin L × Bool) ↪ Fin n :=
  ⟨fun d ↦ B.label (some (.inr (.inl d))),fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj
    (Option.some.inj (B.label.injective h)))⟩

/-- Data labels indexed by group and copy. -/
def datum : Fin m × Fin L ↪ Fin n :=
  ⟨fun d ↦ B.pair (d.1,d.2,true),by rintro ⟨a,b⟩ ⟨c,d⟩ h; simpa using B.pair.injective h⟩

/-- Full anchor set. -/
def anchors := univ.map B.anchor

/-- Data population. -/
def population := univ.map B.datum

/-- Required surviving anchors. -/
def row (i : Fin m) := (B.W i).map B.anchor

theorem row_sub (i : Fin m) : B.row i ⊆ B.anchors := by
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_map.mp hx
  exact mem_map.mpr ⟨j,mem_univ _,rfl⟩

theorem pair_out (d) : B.pair d ∉ insert B.probe B.anchors := by
  simp only [probe,anchors,mem_insert,mem_map]
  change ¬(B.label (some (.inr (.inl d))) = B.label none ∨
    ∃ j ∈ univ, B.label (some (.inl j)) = B.label (some (.inr (.inl d))))
  simp

theorem disjoint : Disjoint B.anchors B.population := by
  rw [disjoint_left]
  intro i hi hd
  obtain ⟨d,_,rfl⟩ := mem_map.mp hd
  exact B.pair_out (d.1,d.2,true) (mem_insert_of_mem hi)

theorem row_inj : Function.Injective B.row := by
  intro i j h
  have hw : B.W i = B.W j := map_injective B.anchor h
  exact B.sorted.injective (congrArg code hw)

/-- The common success probabilities off the probe. -/
def prob (i : Fin n) : ℝ :=
  match B.label.symm i with
  | some (.inl j) => success j
  | some (.inr (.inl (_,_,true))) => rate k m L
  | _ => 0

/-- The nonzero marks off the probe. -/
def mark (i : Fin n) : ℝ :=
  match B.label.symm i with
  | some (.inl _) => 1
  | some (.inr (.inl (j,_,true))) => B.v j
  | _ => 0

@[simp] theorem label_anchor (j : Fin k) :
    B.label.symm (B.anchor j) = some (.inl j) := B.label.symm_apply_apply _

@[simp] theorem label_datum (d : Fin m × Fin L) :
    B.label.symm (B.datum d) = some (.inr (.inl (d.1,d.2,true))) := B.label.symm_apply_apply _

theorem mem_anchors {i : Fin n} :
    i ∈ B.anchors ↔ ∃ j, B.label.symm i = some (.inl j) := by
  simp only [anchors,mem_map,mem_univ,true_and]
  exact exists_congr fun j ↦ by rw [← B.label.symm.injective.eq_iff, label_anchor, eq_comm]

theorem mem_population {i : Fin n} :
    i ∈ B.population ↔ ∃ j l, B.label.symm i = some (.inr (.inl (j,l,true))) := by
  simp only [population,mem_map,mem_univ,true_and,Prod.exists]
  exact exists_congr fun j ↦ exists_congr fun l ↦ by
    rw [← B.label.symm.injective.eq_iff, label_datum, eq_comm]

theorem prob_mem (i) : B.prob i ∈ Set.Icc (0:ℝ) 1 := by
  rw [prob]
  split
  · exact success_mem B.hk _
  · exact ⟨(rate_pos B.hk B.hm B.hL).le,rate_le B.hk B.hm B.hL⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem mark_mem (i) : B.mark i ∈ Set.Icc (0:ℝ) 1 := by
  rw [mark]
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact B.v_mem _
  · exact ⟨le_rfl,zero_le_one⟩

private lemma outside {i} (ha : i ∉ B.anchors) (hd : i ∉ B.population) :
    B.prob i = 0 ∧ B.mark i = 0 := by
  rw [mem_anchors] at ha
  rw [mem_population] at hd
  unfold prob mark
  split <;> grind

/-- The continuation experiment retains only the anchor set selected by the query. -/
def query (i : Fin m) : Query n where
  A := B.row i
  D := B.population
  disj := Disjoint.mono_left (B.row_sub i) B.disjoint
  rate := rate k m L
  p j := if j ∈ B.row i ∪ B.population then B.prob j else 0
  v j := if j ∈ B.row i ∪ B.population then B.mark j else 0
  prob j := by split; exact B.prob_mem j; exact ⟨le_rfl,zero_le_one⟩
  mark j := by split; exact B.mark_mem j; exact ⟨le_rfl,zero_le_one⟩
  anchor j hj := by
    rw [ite_eq_left (mem_union_left _ hj)]
    obtain ⟨a,ha⟩ := B.mem_anchors.mp (B.row_sub i hj)
    simp [mark,ha]
  data j hj := by
    rw [ite_eq_left (mem_union_right _ hj)]
    obtain ⟨a,b,ha⟩ := B.mem_population.mp hj
    simp [prob,ha]
  zero j ha hd := by simp [ha,hd]

theorem query_data (i : Fin m) (d : Fin m × Fin L) :
    (B.query i).p (B.datum d) = rate k m L ∧ (B.query i).v (B.datum d) = B.v d.1 := by
  have hd : B.datum d ∈ B.population := mem_map.mpr ⟨d,mem_univ _,rfl⟩
  simp [query,hd,prob,mark]

theorem off_probe {j} (hj : j ≠ B.probe) :
    0 ∈ (B.game j).support ∧ 1 - B.prob j ≤ (B.game j).mass 0 ∧
    ∀ f, (B.game j).mean f = B.prob j * f (B.mark j) + (1-B.prob j) * f 0 := by
  have hn : B.label.symm j ≠ none := fun h ↦ hj (B.label.symm.injective
    (h.trans (B.label.symm_apply_apply _).symm))
  unfold game prob mark
  rcases he : B.label.symm j with _ | (a | (⟨g,l,b⟩ | p))
  · contradiction
  · exact ⟨(coin_failure ..).1,(coin_failure ..).2,fun _ ↦ coin_mean ..⟩
  · cases b <;> exact ⟨(coin_failure ..).1,(coin_failure ..).2,fun _ ↦ coin_mean ..⟩
  · exact ⟨(coin_failure ..).1,(coin_failure ..).2,fun _ ↦ coin_mean ..⟩

variable {T : Finset (Fin n)}

theorem query_realizes (i : Fin m) (hp : B.probe ∉ T) (ht : T ∩ B.anchors = B.row i) :
    realizes (B.query i) B.game T := by
  intro j hj f
  have h := (B.off_probe (show j ≠ B.probe from by rintro rfl; contradiction)).2.2 f
  by_cases he : j ∈ B.row i ∪ B.population
  · simpa only [query,ite_eq_left he] using h
  · simp only [mem_union,not_or] at he
    have hn : j ∉ B.anchors := fun hh ↦ he.1 (ht ▸ mem_inter.mpr ⟨hj,hh⟩)
    obtain ⟨hp',hv⟩ := B.outside hn he.2
    simp [query,he.1,he.2,h,hp',hv]

private lemma anchor_prod (s : Finset (Fin k)) :
    (∏ j ∈ s.map B.anchor, (1-B.prob j)) = u k ^ (∑ j ∈ s, exponent j) := by
  rw [prod_map, ← prod_pow_eq_pow_sum]
  simp [prob,success]

theorem row_base (i : Fin m) (ht : B.row i ⊆ T) : base (B.query i) T = B.x i := by
  rw [base,show (B.query i).A = B.row i from rfl,inter_eq_right.mpr ht,x,← B.word_exp i,
    ← B.anchor_prod]
  congr 1
  exact prod_congr rfl fun j hj ↦ by rw [query]; simp [show j ∈ B.row i from hj]

theorem proper_base (i j : Fin m) (ht : T ⊂ B.row i) :
    base (B.query i) T + 5000 / Q k ≤ B.x j := by
  let U := (B.W i).filter fun a ↦ B.anchor a ∈ T
  have he : U.map B.anchor = T := by
    ext a
    constructor
    · intro ha
      obtain ⟨l,hl,rfl⟩ := mem_map.mp ha
      exact (mem_filter.mp hl).2
    · intro h
      obtain ⟨l,hl,rfl⟩ := mem_map.mp (ht.1 h)
      exact mem_map.mpr ⟨l,mem_filter.mpr ⟨hl,h⟩,rfl⟩
  have hs : U ⊂ B.W i := map_ssubset_map.mp (show U.map B.anchor ⊂ B.row i by rwa [he])
  have hh := B.proper_gap i j hs
  rw [← B.anchor_prod, he] at hh
  rw [base,show (B.query i).A = B.row i from rfl,inter_eq_left.mpr ht.1]
  convert hh using 3
  exact prod_congr rfl fun a ha ↦ by simp [query,ht.1 ha]

theorem total_rate : (∑ j ∈ B.population, B.prob j) = 10 / Q k := by
  rw [← load_eq B.hk B.hm B.hL]
  simp [population,prob,sum_map]

theorem load_bound (i : Fin m) (T : Finset (Fin n)) :
    load (B.query i) T ≤ 10 / Q k := by
  rw [← B.total_rate]
  have he : load (B.query i) T = ∑ j ∈ T ∩ B.population, B.prob j := by
    unfold load
    refine (sum_subset_zero_on_sdiff (s₁ := T ∩ B.population) ?_ ?_ ?_).symm
    · intro j hj
      obtain ⟨h,h'⟩ := mem_inter.mp hj
      exact mem_sdiff.mpr ⟨h,fun h₁ ↦ disjoint_left.mp (B.query i).disj h₁ h'⟩
    · intro j hj
      obtain ⟨⟨h,h'⟩,he⟩ := (show (j ∈ T ∧ j ∉ (B.query i).A) ∧ j ∉ T ∩ B.population by
        simpa only [mem_sdiff] using hj)
      exact ((B.query i).zero j h' (fun hd ↦ he (mem_inter.mpr ⟨h,hd⟩))).1
    · exact fun j hj ↦ by simp [query,(mem_inter.mp hj).2]
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun j _ _ ↦ (B.prob_mem j).1)

theorem probe_out : B.probe ∉ B.anchors := by simp [mem_anchors,probe]

theorem all_zero : 1/2 ≤ ∏ j ∈ univ.erase B.probe, (B.game j).mass 0 := by
  have hq := Qbound B.hk
  have hP : 1/2 ≤ (∏ j ∈ B.anchors, (1-B.prob j)) * ∏ j ∈ B.population, (1-B.prob j) := by
    have ha : (97:ℝ)/100 ≤ ∏ j ∈ B.anchors, (1-B.prob j) := by
      rw [anchors,anchor_prod]
      apply failure_bound B.hk
      have hc := code_lt (univ : Finset (Fin k)) k (fun l _ ↦ l.isLt)
      simp only [exponent, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul]
      have hk := B.hk
      have hm : M k ≤ k * M k := Nat.le_mul_of_pos_left _ (by omega)
      unfold code M at *
      nlinarith
    have hd : (9:ℝ)/10 ≤ ∏ j ∈ B.population, (1-B.prob j) := by
      rw [population,prod_map]
      simp only [prob,label_datum,prod_const,card_univ,Fintype.card_prod,Fintype.card_fin]
      have hle := rate_le B.hk B.hm B.hL
      have hu := one_add_mul_le_pow (show (-2:ℝ) ≤ -rate k m L by linarith) (m*L)
      rw [Nat.cast_mul, ← sub_eq_add_neg, mul_neg, load_eq B.hk B.hm B.hL] at hu
      have he : (10:ℝ) / Q k ≤ 1/10 := (div_le_iff₀ (Qpos B.hk)).mpr (by linarith)
      linarith
    exact le_trans (by norm_num) (mul_le_mul ha hd (by norm_num) (by linarith))
  have hs : B.anchors ∪ B.population ⊆ univ.erase B.probe := by
    intro j hj
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    rcases mem_union.mp hj with ha | hd
    · exact B.probe_out ha
    · simp [mem_population,probe] at hd
  rw [← prod_union B.disjoint,prod_subset hs] at hP
  · exact hP.trans (prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (B.prob_mem i).2)
      (fun i hi ↦ (B.off_probe (mem_erase.mp hi).1).2.1))
  · intro i _ hi
    simp only [mem_union,not_or] at hi
    rw [(B.outside hi.1 hi.2).1,sub_zero]

/-- Group of a data label. The value on other labels is immaterial. -/
def group (a : Fin n) : Fin m :=
  match B.label.symm a with
  | some (.inr (.inl (i,_,_))) => i
  | _ => ⟨0,B.hm⟩

@[simp] theorem group_datum (d : Fin m × Fin L) : B.group (B.datum d) = d.1 := by
  simp [group]

theorem marked_data (i : Fin m) {a} (ha : a ∈ B.population) :
    (B.query i).v a = B.v (B.group a) := by
  obtain ⟨d,_,rfl⟩ := mem_map.mp ha
  rw [group_datum,(B.query_data i d).2]

/-- Data labels from one specified group in the suffix. -/
def band (T : Finset (Fin n)) (j : Fin m) :=
  (T ∩ B.population).filter fun a ↦ B.group a = j

/-- Groups whose counts are already revealed in the sequential decoder. -/
def higher (T : Finset (Fin n)) (i : Fin m) :=
  (T ∩ B.population).filter fun a ↦ i < B.group a

/-- The eligible list before the first anchor. -/
def eligible (T : Finset (Fin n)) (i : Fin m) :=
  B.higher T i ∪ B.band T i

theorem eligible_mem (i : Fin m) {a} :
    a ∈ B.eligible T i ↔ a ∈ T ∩ B.population ∧ i ≤ B.group a := by
  simp only [eligible,higher,band,mem_union,mem_filter]
  grind

theorem band_count (T : Finset (Fin n)) (i : Fin m) :
    (B.band T i).card = (univ.filter fun l : Fin L ↦ B.pair (i,l,true) ∈ T).card := by
  symm
  refine card_bij (fun l _ ↦ B.datum (i,l)) ?_ ?_ ?_
  · intro l hl
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp hl).2,
      mem_map.mpr ⟨(i,l),mem_univ _,rfl⟩⟩,B.group_datum _⟩
  · exact fun _ _ _ _ h ↦ congrArg Prod.snd (B.datum.injective h)
  intro a ha
  obtain ⟨ht,hg⟩ := mem_filter.mp ha
  obtain ⟨ht,hp⟩ := mem_inter.mp ht
  obtain ⟨⟨j,l⟩,_,rfl⟩ := mem_map.mp hp
  rw [group_datum] at hg
  change j = i at hg
  subst j
  exact ⟨l,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩

theorem query_switch (T : Finset (Fin n)) (i : Fin m) :
    Switch (B.query i) T (B.eligible T i) := by
  have hq := Qpos B.hk
  have h := B.load_bound i T
  have he : base (B.query i) (B.query i).A = B.x i := B.row_base i (Subset.refl _)
  constructor
  · intro a _ hd ha
    rw [he,B.marked_data i hd]
    have hl : B.x i ≤ B.x (B.group a) := by
      rcases ((B.eligible_mem i).mp ha).2.eq_or_lt with h | h
      · rw [h]
      · exact (le_add_of_nonneg_right (by positivity)).trans (B.separated h)
    have hv := (B.data_gap (B.group a)).1
    simp only [div_eq_mul_inv] at hv h
    linarith [inv_pos.mpr hq]
  · intro a ht hd hn
    rw [he,B.marked_data i hd]
    have hlt : B.group a < i := lt_of_not_ge fun h ↦
      hn ((B.eligible_mem i).mpr ⟨mem_inter.mpr ⟨ht,hd⟩,h⟩)
    have hv := (B.data_gap (B.group a)).2
    have hs := B.separated hlt
    simp only [div_eq_mul_inv] at hs hv
    linarith [inv_pos.mpr hq]
  · intro U hu a _ hd
    rw [B.marked_data i hd]
    have hs := B.proper_base i (B.group a) hu
    have hv := (B.data_gap (B.group a)).1
    simp only [div_eq_mul_inv] at hs hv h
    linarith [inv_pos.mpr hq]

theorem query_margin (T : Finset (Fin n)) (i : Fin m) {a} (ha : a ∈ B.band T i) :
    (((B.query i).A.card:ℝ)+1)*(80*mesh k m L) ≤ (B.query i).p a *
      ((B.query i).v a - (base (B.query i) (B.query i).A + load (B.query i) T)) := by
  obtain ⟨ht,hg⟩ := mem_filter.mp ha
  have hd := (mem_inter.mp ht).2
  have hc : (B.query i).A.card = t := by simp [query,row,B.size]
  rw [hc, (B.query i).data a hd, B.marked_data i hd, hg,
    show (B.query i).A = B.row i from rfl, B.row_base i (Subset.refl _),
    show (B.query i).rate = rate k m L from rfl]
  have hp := rate_pos B.hk B.hm B.hL
  have hq := Qpos B.hk
  refine le_trans (b := rate k m L * (989/Q k)) ?_ (mul_le_mul_of_nonneg_left ?_ hp.le)
  · have hm := Mpos (k := k)
    have hk : 2 ≤ k := B.hk
    have ht : (t:ℝ)+1 ≤ k := by
      exact_mod_cast (show t+1 ≤ k by have := B.even; omega)
    unfold mesh Q
    push_cast
    field_simp
    linarith
  · have hl := B.load_bound i T
    have hv := (B.data_gap i).1
    simp only [div_eq_mul_inv] at hl hv ⊢
    linarith

theorem num_le (i : Fin m) : B.num i ≤ Q k := by
  have h := (div_le_iff₀ (Qpos B.hk)).mp (B.v_mem i).2
  rw [one_mul] at h
  exact_mod_cast h

/-- Number and aggregate integer mark of the surviving data. -/
abbrev Advice (k m L : ℕ) := Fin (m*L+1) × Fin (Q k*m*L+1)

theorem size_bound (T : Finset (Fin n)) : (T ∩ B.population).card ≤ m*L :=
  (card_le_card inter_subset_right).trans (by simp [population])

/-- Charge both statistics to the advice alphabet. -/
def advice (T : Finset (Fin n)) : Advice k m L :=
  (⟨(T ∩ B.population).card,Nat.lt_succ_of_le (B.size_bound T)⟩,
   ⟨∑ a ∈ T ∩ B.population, B.num (B.group a),by
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ∑ _ ∈ T ∩ B.population, Q k := sum_le_sum fun a _ ↦ B.num_le _
      _ = (T ∩ B.population).card * Q k := by simp
      _ ≤ m*L*Q k := Nat.mul_le_mul_right _ (B.size_bound T)
      _ = Q k*m*L := by ring⟩)

private lemma advice_sum (i : Fin m) (T : Finset (Fin n)) :
    (∑ a ∈ T ∩ B.population, (B.query i).v a) = ((B.advice T).2.val : ℝ) / Q k := by
  simp only [advice,Nat.cast_sum,sum_div]
  exact sum_congr rfl fun a ha ↦ B.marked_data i (mem_inter.mp ha).2

private lemma higher_sum (T : Finset (Fin n)) (i : Fin m) (f : Fin m → ℝ) :
    (∑ a ∈ B.higher T i, f (B.group a)) =
      ∑ j ∈ univ.filter (i < ·), ((B.band T j).card : ℝ) * f j := by
  simpa [higher,band] using
    (sum_fiberwise_eq_sum_filter' (T ∩ B.population) (univ.filter (i < ·)) B.group f).symm

private lemma matched_sum {U : Finset (Fin n)} (i : Fin m)
    (he : ∀ j, i < j → (B.band T j).card = (B.band U j).card)
    (Y : Finset (Fin n)) (hy : Y ⊆ B.band U i) (hc : (B.band T i).card = Y.card)
    (f : Fin m → ℝ) :
    (∑ a ∈ B.eligible T i, f (B.group a)) =
      ∑ a ∈ B.higher U i ∪ Y, f (B.group a) := by
  have hd (T) : Disjoint (B.higher T i) (B.band T i) := by
    rw [disjoint_left]
    exact fun a ha hb ↦ ((mem_filter.mp ha).2.ne (mem_filter.mp hb).2.symm)
  have hb (T Y) (h : Y ⊆ B.band T i) :
      (∑ a ∈ Y, f (B.group a)) = (Y.card : ℝ) * f i := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun a ha ↦ by rw [(mem_filter.mp (h ha)).2]
  rw [eligible, sum_union (hd T), sum_union (Disjoint.mono_right hy (hd U)),
    hb T _ (Subset.refl _), hb U Y hy, hc, B.higher_sum, B.higher_sum]
  exact congrArg (· + _) (sum_congr rfl fun j hj ↦ by rw [he j (mem_filter.mp hj).2])

private lemma eligible_subset (T : Finset (Fin n)) (i : Fin m) :
    B.eligible T i ⊆ T ∩ B.population :=
  fun _ ha ↦ ((B.eligible_mem i).mp ha).1

private lemma query_sum (i : Fin m) {E : Finset (Fin n)} (he : E ⊆ B.population) :
    (∑ a ∈ E, (B.query i).v a) = ∑ a ∈ E, B.v (B.group a) :=
  sum_congr rfl fun _ ha ↦ B.marked_data i (he ha)

/-- Continuation in the row identifies the current count after the higher counts
and the two advice integers have been specified. -/
theorem separated_query {U : Finset (Fin n)} (i : Fin m)
    (ht : T.card = U.card) (hp : B.probe ∉ T) (hp' : B.probe ∉ U)
    (hw : T ∩ B.anchors = B.row i) (hw' : U ∩ B.anchors = B.row i)
    (ha : B.advice T = B.advice U)
    (he : ∀ j, i < j → (B.band T j).card = (B.band U j).card)
    (hlt : (B.band T i).card < (B.band U i).card) :
    bellman B.game T.card T + 40*mesh k m L ≤ bellman B.game U.card U := by
  obtain ⟨Y,hy,hc⟩ := exists_subset_card_eq hlt.le
  let F := B.higher U i ∪ Y
  have hf : F ⊆ B.eligible U i := union_subset_union (Subset.refl _) hy
  have heT := B.eligible_subset T i
  have heU := B.eligible_subset U i
  have hcard : (B.eligible T i).card = F.card := by
    simpa [F] using B.matched_sum i he Y hy hc.symm (fun _ ↦ 1)
  have hm : (∑ a ∈ B.eligible T i, (B.query i).v a) = ∑ a ∈ F, (B.query i).v a := by
    rw [B.query_sum i (heT.trans inter_subset_right),
      B.query_sum i ((hf.trans heU).trans inter_subset_right)]
    exact B.matched_sum i he Y hy hc.symm B.v
  have hmargin (a) (h : a ∈ B.eligible U i \ F) : a ∈ B.band U i :=
    (mem_union.mp (mem_sdiff.mp h).1).resolve_left
      (fun h' ↦ (mem_sdiff.mp h).2 (mem_union_left Y h'))
  have hs : F ⊂ B.eligible U i := by
    refine ⟨hf,fun hh ↦ ?_⟩
    have hsub : B.band U i ⊆ Y := by
      intro a h
      exact (mem_union.mp (hh (mem_union_right _ h))).resolve_left fun h' ↦
        (mem_filter.mp h').2.ne (mem_filter.mp h).2.symm
    exact hlt.not_ge ((card_le_card hsub).trans hc.le)
  have hv : (∑ a ∈ T ∩ B.population, (B.query i).v a) =
      ∑ a ∈ U ∩ B.population, (B.query i).v a := by
    rw [B.advice_sum, B.advice_sum, ha]
  have hd : (T ∩ B.population).card = (U ∩ B.population).card :=
    congrArg (fun d : Advice k m L ↦ d.1.val) ha
  have hk := mesh_pos B.hk B.hm B.hL
  have hl : load (B.query i) U ≤ 1/2 :=
    (B.load_bound i U).trans ((div_le_iff₀ (Qpos B.hk)).mpr (by linarith [Qbound B.hk]))
  refine le_trans ?_ (triangular (B.query i) ht
    (show B.row i ⊆ T by rw [← hw]; exact inter_subset_left)
    (show B.row i ⊆ U by rw [← hw']; exact inter_subset_left) heT hf heU hd hv hcard hm
    (B.query_realizes i hp hw) (B.query_realizes i hp' hw')
    (B.query_switch T i) (B.query_switch U i) hk hl
    (fun a h ↦ B.query_margin U i (hmargin a h)))
  apply add_le_add le_rfl
  refine le_mul_of_one_le_left (by positivity) ?_
  have h' : (F.card : ℝ) + 1 ≤ (B.eligible U i).card := by
    exact_mod_cast (show F.card+1 ≤ (B.eligible U i).card from card_lt_card hs)
  linarith

/-- Advice depends on the counts only, hence is common to all queries. -/
theorem advice_eq {U : Finset (Fin n)}
    (h : ∀ j, (B.band T j).card = (B.band U j).card) :
    B.advice T = B.advice U := by
  have aux (f : Fin m → ℕ) :
      (∑ a ∈ T ∩ B.population, f (B.group a)) =
        ∑ a ∈ U ∩ B.population, f (B.group a) := by
    rw [← sum_fiberwise' _ B.group, ← sum_fiberwise' (U ∩ B.population) B.group]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_const, sum_const]
    exact congrArg (fun d : ℕ ↦ d • f j) (h j)
  apply Prod.ext <;> apply Fin.ext
  · simpa [advice] using aux (fun _ ↦ 1)
  · exact aux B.num

theorem price_in_row (i : Fin m) (hp : B.probe ∉ T) (hw : T ∩ B.anchors = B.row i) :
    bellman B.game T.card T ∈ Set.Icc (B.x i) (B.x i + R k m L * mesh k m L) := by
  obtain ⟨hl,hu,_⟩ := continuation_bounds (B.query i) (B.query_realizes i hp hw) _ rfl
  have hs : B.row i ⊆ T := by rw [← hw]; exact inter_subset_left
  rw [← B.row_base i hs, row_width B.hk B.hm B.hL]
  exact ⟨hl,hu.trans (add_le_add le_rfl (B.load_bound i T))⟩

end Design

end ProphetSeparation.PolyMemory

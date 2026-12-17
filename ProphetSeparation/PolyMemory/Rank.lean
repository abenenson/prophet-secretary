module

public import ProphetSeparation.WidthBarrier.Bridge
public import ProphetSeparation.Bellman
public import ProphetSeparation.PolyMemory.Coupling
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Max

/-!
# Rank policies for controllers with no designated labels

Fixing all dates replaces the time input at each step by a constant depending on the rank.
The writable state space is unchanged.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.PolyMemory

open WidthBarrier Finset
open scoped BigOperators

variable {n S : ℕ}

/-- A positional machine with exactly `S` live states. -/
structure Machine (n S : ℕ) where
  init : Fin S
  step : ℕ → Fin S → Fin n → ℝ → Option (Fin S)

/-- Run on a reverse-chronological history, keeping a stop absorbing. -/
def Machine.run (M : Machine n S) : History n → Option (Fin S)
  | [] => some M.init
  | (i,v) :: h => (M.run h).bind fun y ↦ M.step h.length y i v

/-- The action taken at the current label and value. -/
def Machine.policy (M : Machine n S) : Policy n :=
  fun h i v ↦ (M.run ((i,v) :: h)).isNone

/-- Fix all date inputs and give each step the blank record. -/
def positional (C : Controller n 0 S) (d : ℕ → ℝ) : Machine n S where
  init := C.init
  step r y i v := C.step r y (record ∅ []) i (d r) v

private lemma blank (C : Controller n 0 S) (l : List (Timed n)) :
    record (visible C none) l = record ∅ [] := by
  have e : C.K = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero C.budget)
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨i,t,v⟩ := x
    funext j
    simpa [record, visible, e] using congrFun ih j

private lemma stamp_length (d : ℕ → ℝ) (h : History n) :
    (stamp d h).length = h.length := by
  induction h with
  | nil => rfl
  | cons x h ih => cases x; simp [stamp, ih]

/-- Fixed dates preserve the state at every history, including after a stop. -/
theorem positional_run (C : Controller n 0 S) (d : ℕ → ℝ) (h : History n) :
    (positional C d).run h = C.state none (stamp d h) := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    obtain ⟨i,v⟩ := x
    rw [Machine.run, stamp, Controller.state, ih, stamp_length, blank]
    rfl

/-- The positional policy factors through the original live state space `Fin S`. -/
theorem positional_policy (C : Controller n 0 S) (d : ℕ → ℝ) :
    (positional C d).policy = fixedDates C none d := by
  funext h i v
  rw [Machine.policy, positional_run, stamp]
  rfl

private lemma finite_play (I : Instance n) (π : Policy n) (k : ℕ) (T : Finset (Fin n))
    (h : History n) : General.play (General.embed I) π k T h = play I π k T h := by
  induction k generalizing T h with
  | zero => rfl
  | succ k ih =>
    rw [General.play, General.nextMean, play, nextMean]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [ih]
    exact (General.atomic_represents (I i)).integral _

/-- Any regret guarantee against positional machines holds for timed controllers
with the same number of live states and no designated or free labels. -/
theorem regret_of_positional (I : Instance n) (C : Controller n 0 S) {δ : ℝ}
    (h : ∀ M : Machine n S, δ ≤ online I - reward I M.policy) :
    δ ≤ General.online (General.embed I) - C.reward (General.embed I) none := by
  rw [General.online_embed, le_sub_comm]
  apply Controller.reward_le_of_fixed_dates
  intro d
  rw [← positional_policy, General.reward, finite_play]
  exact le_sub_comm.mp (h (positional C d))

/-- If the payoffs are at most one, an absolute regret bound also holds relatively. -/
theorem relative_of_absolute (I : Instance n) (C : Controller n 0 S)
    (hv : ∀ i, ∀ v ∈ (I i).support, v ≤ 1) {δ : ℝ} (hd : 0 ≤ δ)
    (h : δ ≤ General.online (General.embed I) - C.reward (General.embed I) none) :
    C.reward (General.embed I) none ≤ (1-δ) * General.online (General.embed I) := by
  have aux (k : ℕ) (T : Finset (Fin n)) (ht : T.card = k) : bellman I k T ≤ 1 := by
    induction k generalizing T with
    | zero => simp [bellman]
    | succ k ih =>
      rw [bellman, nextMean, ← expect_eq_sum_div_card]
      refine expect_le (card_pos.mp (by omega)) fun i hi ↦ ?_
      apply le_trans (b := ∑ v ∈ (I i).support, (I i).mass v)
      · exact sum_le_sum fun v h' ↦ mul_le_of_le_one_right ((I i).mass_nonneg _ h')
          (max_le (hv i v h') (ih _ (by rw [card_erase_of_mem hi, ht]; omega)))
      · exact (I i).total.le
  have ho : General.online (General.embed I) ≤ 1 := by
    rw [General.online_embed]
    exact aux _ _ (by simp)
  linarith [mul_le_of_le_one_right hd ho]

variable (I : Instance n) (M : Machine n S)

/-- Continuation from a live state at rank `r`, with `k` labels left. -/
def live : ℕ → Finset (Fin n) → ℕ → Fin S → ℝ
  | 0, _, _, _ => 0
  | k+1, T, r, y => nextMean I T fun i v ↦
      match M.step r y i v with
      | none => v
      | some z => live k (T.erase i) (r+1) z

private lemma live_eq (k : ℕ) (T : Finset (Fin n)) (h : History n) (y : Fin S)
    (hy : M.run h = some y) : live I M k T h.length y = play I M.policy k T h := by
  induction k generalizing T h y with
  | zero => rfl
  | succ k ih =>
    rw [live, play]
    congr 1
    funext i v
    have he : M.run ((i,v) :: h) = M.step h.length y i v := by rw [Machine.run, hy]; rfl
    rw [Machine.policy, he]
    cases hs : M.step h.length y i v with
    | none => rfl
    | some z => exact ih _ _ z (he.trans hs)

private lemma live_bounds (k : ℕ) (T : Finset (Fin n)) (r : ℕ) (y : Fin S) :
    0 ≤ live I M k T r y ∧ live I M k T r y ≤ bellman I k T := by
  induction k generalizing T r y with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ k ih =>
    rw [live, bellman]
    constructor
    · refine div_nonneg (sum_nonneg fun i _ ↦ sum_nonneg fun v hv ↦
        mul_nonneg ((I i).mass_nonneg _ hv) ?_) (Nat.cast_nonneg _)
      dsimp only
      split
      · exact (I i).value_nonneg _ hv
      · exact (ih _ _ _).1
    · apply nextMean_mono
      intro i _ v _
      split
      · exact le_max_left ..
      · exact (ih _ _ _).2.trans (le_max_right ..)

/-- Bellman loss for a single stop or continuation decision. -/
def actionLoss (x v : ℝ) (stop : Bool) := max v x - if stop then v else x

/-- Probe loss on zero prefixes, averaged over the uniform recursive order. After
a stop on zero the simulated machine keeps its current state. -/
def planted (p : Fin n) : ℕ → Finset (Fin n) → ℕ → Fin S → ℝ
  | 0, _, _, _ => 0
  | k+1, T, r, y => 𝔼 i ∈ T, if i = p then
      (I i).mean fun v ↦ actionLoss (bellman I k (T.erase i)) v (M.step r y i v).isNone
    else planted p k (T.erase i) (r+1) ((M.step r y i 0).getD y)

private lemma actionLoss_nonneg (x v : ℝ) (stop : Bool) : 0 ≤ actionLoss x v stop := by
  unfold actionLoss
  split
  · exact sub_nonneg.mpr (le_max_left ..)
  · exact sub_nonneg.mpr (le_max_right ..)

private lemma planted_nonneg (p : Fin n) (k : ℕ) (T : Finset (Fin n)) (r : ℕ) (y : Fin S) :
    0 ≤ planted I M p k T r y := by
  induction k generalizing T r y with
  | zero => exact le_rfl
  | succ k ih =>
    rw [planted]
    refine expect_nonneg fun i _ ↦ ?_
    split
    · exact sum_nonneg fun v hv ↦ mul_nonneg ((I i).mass_nonneg _ hv) (actionLoss_nonneg ..)
    · exact ih ..

private def deficit (k : ℕ) (T : Finset (Fin n)) (r : ℕ) (y : Fin S)
    (i : Fin n) (v : ℝ) :=
  max v (bellman I k (T.erase i)) - match M.step r y i v with
    | none => v
    | some z => live I M k (T.erase i) (r+1) z

private lemma deficit_ge (k : ℕ) (T : Finset (Fin n)) (r : ℕ) (y : Fin S)
    (i : Fin n) (v : ℝ) :
    actionLoss (bellman I k (T.erase i)) v (M.step r y i v).isNone ≤
      deficit I M k T r y i v := by
  unfold actionLoss deficit
  cases M.step r y i v with
  | none => exact le_rfl
  | some z => exact sub_le_sub_left (live_bounds I M k (T.erase i) (r+1) z).2 _

private lemma zero_deficit (k : ℕ) (T : Finset (Fin n)) (r : ℕ) (y : Fin S)
    (i : Fin n) :
    bellman I k (T.erase i) - live I M k (T.erase i) (r+1) ((M.step r y i 0).getD y) ≤
      deficit I M k T r y i 0 := by
  rw [deficit, max_eq_right (bellman_nonneg ..)]
  cases M.step r y i 0 with
  | none => exact sub_le_sub_left (live_bounds I M k _ (r+1) y).1 _
  | some z => exact le_rfl

private lemma one_step (k : ℕ) (T : Finset (Fin n)) (r : ℕ) (y : Fin S) :
    bellman I (k+1) T - live I M (k+1) T r y =
      𝔼 i ∈ T, (I i).mean (deficit I M k T r y i) := by
  rw [bellman, live, nextMean, nextMean, expect_eq_sum_div_card, ← sub_div,
    ← sum_sub_distrib]
  exact congrArg (· / (T.card : ℝ)) (sum_congr rfl fun i _ ↦ by
    simp only [Law.mean, deficit, mul_sub, sum_sub_distrib])

private lemma plant_weight (p : Fin n) (h0 : ∀ i, i ≠ p → 0 ∈ (I i).support)
    (k : ℕ) (T : Finset (Fin n)) (r : ℕ) (y : Fin S) :
    (∏ i ∈ T.erase p, (I i).mass 0) * planted I M p k T r y ≤
      bellman I k T - live I M k T r y := by
  induction k generalizing T r y with
  | zero => simp [bellman, live, planted]
  | succ k ih =>
    rw [one_step, planted, mul_expect]
    refine expect_le_expect fun i hi ↦ ?_
    split
    · refine (mul_le_of_le_one_left
        (sum_nonneg fun v hv ↦ mul_nonneg ((I i).mass_nonneg _ hv)
          (actionLoss_nonneg ..)) ?_).trans ?_
      · apply prod_le_one₀
        · exact fun j hj ↦ (I j).mass_nonneg _ (h0 j (mem_erase.mp hj).1)
        · intro j hj
          rw [← (I j).total]
          exact single_le_sum (I j).mass_nonneg (h0 j (mem_erase.mp hj).1)
      · exact sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left
          (deficit_ge ..) ((I i).mass_nonneg _ hv)
    next hne =>
      have hz := h0 i hne
      rw [← mul_prod_erase (T.erase p) (fun j ↦ (I j).mass 0) (mem_erase.mpr ⟨hne,hi⟩),
        erase_right_comm, mul_assoc]
      refine (mul_le_mul_of_nonneg_left ((ih _ _ _).trans (zero_deficit I M k T r y i))
        ((I i).mass_nonneg 0 hz)).trans ?_
      exact single_le_sum (f := fun v ↦ (I i).mass v * deficit I M k T r y i v)
        (fun v hv ↦ mul_nonneg ((I i).mass_nonneg _ hv)
          ((actionLoss_nonneg ..).trans (deficit_ge ..))) hz

/-- The cost at one probe on planted zero prefixes is a lower bound on regret
after multiplying by the all-zero probability off the probe. -/
theorem plant_regret (p : Fin n) (h0 : ∀ i, i ≠ p → 0 ∈ (I i).support) :
    (∏ i ∈ univ.erase p, (I i).mass 0) * planted I M p n univ 0 M.init ≤
      online I - reward I M.policy := by
  rw [reward, ← live_eq I M n univ [] M.init rfl]
  exact plant_weight I M p h0 n univ 0 M.init

/-- A uniform planted loss bound on all positional machines suffices even with dates. -/
theorem regret_of_planted (C : Controller n 0 S) (p : Fin n)
    (h0 : ∀ i, i ≠ p → 0 ∈ (I i).support)
    (hp : 1/2 ≤ ∏ i ∈ univ.erase p, (I i).mass 0)
    {δ : ℝ} (h : ∀ D : Machine n S, 2 * δ ≤ planted I D p n univ 0 D.init) :
    δ ≤ General.online (General.embed I) - C.reward (General.embed I) none := by
  refine regret_of_positional I C fun D ↦ le_trans ?_ (plant_regret I D p h0)
  exact le_trans (by linarith [h D])
    (mul_le_mul_of_nonneg_right hp (planted_nonneg I D p n univ 0 D.init))

/-- Points at which the machine continues, with the bottom index included by default. -/
def rejects (R : ℕ) (x h : ℝ) (b : ℝ → Bool) : Finset ℕ :=
  insert 0 ((range (R+1)).filter fun s ↦ b (x + s * h) = false)

/-- Estimate a continuation from the largest rejected point in its row. -/
def rowEstimate (R : ℕ) (x h : ℝ) (b : ℝ → Bool) : ℝ :=
  x + (rejects R x h b).max' (insert_nonempty ..) * h

/-- A bad estimate forces a costly decision, with no monotonicity assumption on actions. -/
theorem bad_row {R : ℕ} {x h V : ℝ} (b : ℝ → Bool) (hh : 0 < h)
    (hv : V ∈ Set.Icc x (x + R * h)) (he : 3*h < |rowEstimate R x h b - V|) :
    ∃ s ∈ range (R+1), h ≤ actionLoss V (x + s * h) (b (x + s * h)) := by
  let d := (rejects R x h b).max' (insert_nonempty ..)
  have hd : d ∈ rejects R x h b := max'_mem ..
  change 3*h < |x + d * h - V| at he
  rcases lt_abs.mp he with hi | lo
  · rcases mem_insert.mp hd with e | hd
    · rw [e, Nat.cast_zero, zero_mul] at hi
      linarith [hv.1]
    obtain ⟨hs,hb⟩ := mem_filter.mp hd
    refine ⟨d,hs,?_⟩
    simp only [actionLoss, hb, Bool.false_eq_true, ↓reduceIte]
    linarith [le_max_left (x + d * h) V]
  · have hdR : d < R := by
      by_contra! hn
      have : (R : ℝ) ≤ d := by exact_mod_cast hn
      linarith [hv.2, mul_le_mul_of_nonneg_right this hh.le]
    have hs : d+1 ∈ range (R+1) := mem_range.mpr (by omega)
    have hb : b (x + (↑(d+1 : ℕ) : ℝ) * h) = true := by
      by_contra! hn
      have hn' : d+1 ∈ rejects R x h b := mem_insert_of_mem (mem_filter.mpr ⟨hs,by simpa using hn⟩)
      exact (Nat.not_succ_le_self d) (le_max' _ _ hn')
    refine ⟨d+1,hs,?_⟩
    rw [actionLoss, hb, ite_eq_left rfl, Nat.cast_add, Nat.cast_one]
    linarith [le_max_right (x + ((d : ℝ)+1)*h) V]

section Decoder

variable {Ω : Type*}

/-- Among feasible completions choose one closest to the estimate, returning
its count. The output on empty tables is zero. -/
def decode (T : Finset Ω) (count : Ω → ℕ) (price : Ω → ℝ) (z : ℝ) : ℕ :=
  if h : T.Nonempty then
    count (T.exists_min_image (fun u ↦ |price u - z|) h).choose
  else 0

/-- Strict separation of count classes makes nearest-price decoding exact. -/
theorem decode_eq {T : Finset Ω} {count : Ω → ℕ} {price : Ω → ℝ} {z h : ℝ}
    (hh : 0 < h) (hsep : ∀ u ∈ T, ∀ v ∈ T, count u < count v →
      price u + 40*h ≤ price v)
    {w : Ω} (hw : w ∈ T) (hz : |z - price w| ≤ 3*h) :
    decode T count price z = count w := by
  have ht : T.Nonempty := ⟨w,hw⟩
  rw [decode, dite_eq_left ht]
  let e := T.exists_min_image (fun u ↦ |price u - z|) ht
  let v := e.choose
  have hv : v ∈ T := e.choose_spec.1
  have hb : |price v - z| ≤ 3*h :=
    (e.choose_spec.2 w hw).trans (by rwa [abs_sub_comm])
  change count v = _
  rcases lt_trichotomy (count v) (count w) with hl | he | hr
  · linarith [hsep v hv w hw hl, (abs_le.mp hb).1, (abs_le.mp hz).1]
  · exact he
  · linarith [hsep w hw v hv hr, (abs_le.mp hb).2, (abs_le.mp hz).2]

/-- A wrong sequential guess costs at least one grid step divided by the
number of entries in the probe law. Rows and entries may overlap. -/
theorem decode_loss {T : Finset Ω} {count : Ω → ℕ} {price : Ω → ℝ}
    {h : ℝ} (hh : 0 < h) (hsep : ∀ u ∈ T, ∀ v ∈ T, count u < count v →
      price u + 40*h ≤ price v)
    {w : Ω} (hw : w ∈ T) (b : ℝ → Bool)
    {m R : ℕ} (x : Fin m → ℝ) (i : Fin m) (L : Law)
    (hl : ∀ f, L.mean f = (∑ j, ∑ s ∈ range (R+1), f (x j + s*h)) / (m * (R+1) : ℝ))
    (hv : price w ∈ Set.Icc (x i) (x i + R * h))
    (he : decode T count price (rowEstimate R (x i) h b) ≠ count w) :
    h / (m * (R+1) : ℝ) ≤ L.mean (fun v ↦ actionLoss (price w) v (b v)) := by
  have hbad : 3*h < |rowEstimate R (x i) h b - price w| :=
    lt_of_not_ge fun hz ↦ he (decode_eq hh hsep hw hz)
  obtain ⟨s,hs,hs'⟩ := bad_row b hh hv hbad
  rw [hl]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (single_le_sum (f := fun j ↦ ∑ t ∈ range (R+1),
    actionLoss (price w) (x j + t*h) (b (x j + t*h)))
      (fun j _ ↦ sum_nonneg fun t _ ↦ actionLoss_nonneg ..) (mem_univ i))
  exact hs'.trans (single_le_sum (f := fun t : ℕ ↦
    actionLoss (price w) (x i + t*h) (b (x i + t*h))) (fun _ _ ↦ actionLoss_nonneg ..) hs)

end Decoder

section Cut

variable {m L R : ℕ} {D : Type*} [Fintype D] [DecidableEq D]

/-- A vector of independent fair orientation sets, one per group. -/
abbrev Bits (m L : ℕ) := Fin m → Finset (Fin L)

private def completions (N : Bits m L → Fin m → ℕ) (advice : Bits m L → D)
    (d : D) (x : Fin m → ℕ) (i : Fin m) :=
  univ.filter fun w ↦ advice w = d ∧ ∀ j, i < j → N w j = x j

omit [Fintype D] in
private lemma completions_eq (N : Bits m L → Fin m → ℕ) (advice : Bits m L → D)
    (d : D) (x y : Fin m → ℕ) (i : Fin m) (h : ∀ j, i < j → x j = y j) :
    completions N advice d x i = completions N advice d y i := by
  ext w
  simp only [completions, mem_filter, mem_univ, true_and]
  exact and_congr_right fun _ ↦ forall_congr' fun j ↦ imp_congr_right fun hj ↦ by rw [h j hj]

private lemma mean_action_nonneg (J : Law) (V : ℝ) (b : ℝ → Bool) :
    0 ≤ J.mean (fun v ↦ actionLoss V v (b v)) :=
  sum_nonneg fun v hv ↦ mul_nonneg (J.mass_nonneg v hv) (actionLoss_nonneg ..)

private lemma cost_of_errors (A : Finset (Fin m)) (cost : Bits m L → Fin m → ℝ)
    (bad : Bits m L → Finset (Fin m)) (hn : ∀ w i, 0 ≤ cost w i)
    {a r : ℝ} (ha : 0 ≤ a) (he : ∀ w, ∀ i ∈ bad w, a ≤ cost w i)
    (hs : ∀ w, bad w ⊆ A)
    (hr : r ≤ 𝔼 w, ((bad w).card : ℝ)) :
    r * a ≤ 𝔼 w, ∑ i, cost w i := by
  refine (mul_le_mul_of_nonneg_right hr ha).trans ?_
  rw [expect_mul]
  refine expect_le_expect fun w _ ↦ ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum (he w)).trans (sum_le_sum_of_subset_of_nonneg
    ((hs w).trans (subset_univ _)) (fun i _ _ ↦ hn w i))

/-- The probe cost of a common prefix. The message can encode every hidden orientation,
but the action in each row is a function only of that message and the probe value.
The decoder additionally receives the charged advice and true higher counts. -/
theorem common_cut {γ q h : ℝ} (A : Finset (Fin m))
    (useful : Fin m → Finset (Fin L)) (shift : Fin m → ℕ)
    (hg : 0 < γ) (hg' : 2*γ ≤ 1) (hL : 0 < L) (ha : 4 ≤ γ * A.card)
    (hu : ∀ i ∈ A, 2*γ*L ≤ (useful i).card)
    (h0 : 0 < q) (h1 : q < 1/4) (he : Real.binEntropy q < γ * Real.log 2 / 8)
    (hd : (Fintype.card (Fin S × D) : ℝ) ≤ ((L:ℝ)+1)^(γ * A.card / 4))
    (msg : Bits m L → Fin S) (action : Fin S → Fin m → ℝ → Bool)
    (advice : Bits m L → D) (V : Bits m L → Fin m → ℝ)
    (hh : 0 < h) (x : Fin m → ℝ) (J : Law)
    (hl : ∀ f, J.mean f = (∑ j, ∑ s ∈ range (R+1), f (x j + s*h)) / (m * (R+1) : ℝ))
    (hv : ∀ w i, V w i ∈ Set.Icc (x i) (x i + R * h))
    (sep : ∀ w w' i, advice w = advice w' →
      (∀ j, i < j → hidden useful shift w j = hidden useful shift w' j) →
      hidden useful shift w i < hidden useful shift w' i → V w i + 40*h ≤ V w' i) :
    q * A.card / 2 * (h / (m * (R+1) : ℝ)) ≤
      𝔼 w, ∑ i, J.mean fun v ↦ actionLoss (V w i) v (action (msg w) i v) := by
  let N := hidden useful shift
  let guess := fun (d : Fin S × D) (z : Fin m → ℕ) (i : Fin m) ↦
    decode (completions N advice d.2 z i) (fun w ↦ N w i) (fun w ↦ V w i)
      (rowEstimate R (x i) h (action d.1 i))
  have dep (d z z' i) (h : ∀ j, i < j → z j = z' j) : guess d z i = guess d z' i := by
    unfold guess
    rw [completions_eq N advice d.2 z z' i h]
  have hr := augmented_index A useful shift hg hg' hL ha hu h0 h1 he hd guess dep
    (fun w ↦ (msg w, advice w))
  refine cost_of_errors A _ _ (fun w i ↦ mean_action_nonneg ..) (by positivity) ?_
    (fun _ ↦ filter_subset ..) hr
  intro w i hi
  let T := completions N advice (advice w) (N w) i
  have hw : w ∈ T := mem_filter.mpr ⟨mem_univ _,rfl,fun _ _ ↦ rfl⟩
  refine decode_loss (count := fun u ↦ N u i) (price := fun u ↦ V u i) hh ?_ hw
    (action (msg w) i) x i J hl (hv w i) (Ne.symm (mem_filter.mp hi).2)
  intro u hu v hv hlt
  obtain ⟨hu',hu''⟩ := (mem_filter.mp hu).2
  obtain ⟨hv',hv''⟩ := (mem_filter.mp hv).2
  exact sep u v i (hu'.trans hv'.symm)
    (fun j hj ↦ (hu'' j hj).trans (hv'' j hj).symm) hlt

end Cut

private lemma order_cons {i : Fin n} {l : List (Fin n)} {T : Finset (Fin n)} :
    i :: l ∈ orders T ↔ i ∈ T ∧ l ∈ orders (T.erase i) := by
  simp only [mem_orders, List.nodup_cons, List.toFinset_cons]
  constructor
  · rintro ⟨⟨hi,hl⟩,rfl⟩
    exact ⟨mem_insert_self ..,hl,(erase_insert (by simpa using hi)).symm⟩
  · rintro ⟨hi,hl,he⟩
    exact ⟨⟨by simp [← List.mem_toFinset, he],hl⟩,by rw [he, insert_erase hi]⟩

/-- Draw a uniform order by exposing its first label. -/
theorem expect_orders (T : Finset (Fin n)) (ht : T.Nonempty) (F : List (Fin n) → ℝ) :
    (𝔼 l ∈ orders T, F l) = 𝔼 i ∈ T, 𝔼 l ∈ orders (T.erase i), F (i :: l) := by
  let Q := fun i ↦ orders (T.erase i)
  trans 𝔼 z ∈ T.sigma Q, F (z.1 :: z.2)
  · symm
    refine expect_bij (fun z _ ↦ z.1 :: z.2) (fun _ hz ↦ order_cons.mpr (mem_sigma.mp hz))
      (fun _ _ ↦ rfl) ?_ ?_
    · rintro ⟨i,l⟩ _ ⟨j,u⟩ _ h
      simp only [List.cons.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    · rintro (_ | ⟨i,l⟩) hl
      · have he := (mem_orders.mp hl).2
        simp only [List.toFinset_nil] at he
        exact (ht.ne_empty he.symm).elim
      exact ⟨⟨i,l⟩,mem_sigma.mpr (order_cons.mp hl),rfl⟩
  · have hc (i) (hi : i ∈ T) : (Q i).card = (T.card-1).factorial := by
      unfold Q
      rw [card_orders, card_erase_of_mem hi]
    simp only [expect_eq_sum_div_card, card_sigma, sum_sigma]
    rw [sum_congr rfl hc, sum_const, smul_eq_mul, Nat.cast_mul, mul_comm, ← div_div]
    congr 1
    rw [div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun i hi ↦ by rw [card_orders, card_erase_of_mem hi, div_eq_mul_inv]

/-- Planted probe loss along one chronological order. -/
def probeScore (p : Fin n) : ℕ → Fin S → List (Fin n) → ℝ
  | _, _, [] => 0
  | r, y, i :: l => if i = p then
      (I i).mean fun v ↦ actionLoss (bellman I l.length l.toFinset) v (M.step r y i v).isNone
    else probeScore p (r+1) ((M.step r y i 0).getD y) l

/-- Probe losses are nonnegative pointwise. -/
theorem probeScore_nonneg (p : Fin n) (r : ℕ) (y : Fin S) (l : List (Fin n)) :
    0 ≤ probeScore I M p r y l := by
  induction l generalizing r y with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [probeScore]
    split
    · exact mean_action_nonneg _ _ (fun v ↦ (M.step r y i v).isNone)
    · exact ih ..

/-- The recursive planted experiment is exactly the average over enumerations. -/
theorem planted_orders (p : Fin n) (k : ℕ) (T : Finset (Fin n)) (hk : T.card = k)
    (r : ℕ) (y : Fin S) :
    planted I M p k T r y = 𝔼 l ∈ orders T, probeScore I M p r y l := by
  induction k generalizing T r y with
  | zero =>
    rw [card_eq_zero.mp hk]
    simp [planted, orders, probeScore]
  | succ k ih =>
    rw [planted, expect_orders T (card_pos.mp (by omega))]
    refine expect_congr rfl fun i hi ↦ ?_
    have e : (T.erase i).card = k := by rw [card_erase_of_mem hi, hk]; omega
    by_cases hp : i = p
    · rw [ite_eq_left hp]
      symm
      have hn : (orders (T.erase i)).Nonempty :=
        card_pos.mp (by rw [card_orders]; exact Nat.factorial_pos _)
      refine (expect_congr rfl ?_).trans (expect_const hn _)
      intro l hl
      obtain ⟨hd,ht⟩ := mem_orders.mp hl
      have hlen := List.toFinset_card_of_nodup hd
      rw [ht,e] at hlen
      rw [probeScore, ite_eq_left hp, ht, ← hlen]
    · rw [ite_eq_right hp, ih _ e]
      exact expect_congr rfl fun l _ ↦ by rw [probeScore, ite_eq_right hp]

/-- Simulate all-zero observations in the same `S` live states. -/
def zeroRun : ℕ → Fin S → List (Fin n) → Fin S
  | _, y, [] => y
  | r, y, i :: l => zeroRun (r+1) ((M.step r y i 0).getD y) l

private lemma skip_prefix (p : Fin n) (r : ℕ) (y : Fin S) (u l : List (Fin n))
    (hu : p ∉ u) :
    probeScore I M p r y (u ++ l) =
      probeScore I M p (r+u.length) (zeroRun M r y u) l := by
  induction u generalizing r y with
  | nil => simp [zeroRun]
  | cons i u ih =>
    simp only [List.mem_cons, not_or] at hu
    rw [List.cons_append, probeScore, ite_eq_right (Ne.symm hu.1), zeroRun, ih _ _ hu.2,
      List.length_cons]
    congr 1
    omega

/-- The action starting from a message at the cut depends only on the common
cut length, the intermediate segment and the mark. -/
def cutAction (p : Fin n) (r : ℕ) (mid : List (Fin n)) (y : Fin S) (v : ℝ) : Bool :=
  (M.step (r + mid.length) (zeroRun M r y mid) p v).isNone

/-- A fixed prefix induces one message for the entire family of intermediate segments. -/
theorem score_cut (p : Fin n) (pre mid post : List (Fin n))
    (h : pre ++ mid ++ (p :: post) ∈ orders univ) :
    probeScore I M p 0 M.init (pre ++ mid ++ (p :: post)) =
      (I p).mean fun v ↦ actionLoss (bellman I post.length post.toFinset) v
        (cutAction M p pre.length mid (zeroRun M 0 M.init pre) v) := by
  have hd := List.disjoint_of_nodup_append (mem_orders.mp h).1
  have hn : p ∉ pre ++ mid := fun hp ↦ hd hp (List.mem_cons_self ..)
  simp only [List.mem_append, not_or] at hn
  rw [List.append_assoc, skip_prefix I M p _ _ _ _ hn.1, Nat.zero_add,
    skip_prefix I M p _ _ _ _ hn.2, probeScore, ite_eq_left rfl]
  rfl

end ProphetSeparation.PolyMemory

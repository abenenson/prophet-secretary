module

public import ProphetSeparation.EPTAS.Encoding
public import ProphetSeparation.EPTAS.Performance
import ProphetSeparation.Winner
import Mathlib.Data.List.Sort
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Computing the scale and the uniform flags

The grid retains repeated endpoints. Their intervals have zero width.
The law of the maximum is used only in the proof of `prepare_scale`.
The executable scans the individual rows, including repeated and null atoms.
`measuredRun_eq` identifies its values with `plan`. The instruction and traversal
charges of the same execution are bounded in `Prep.bill_bounds` and `prepare_cost`.
-/

@[expose] public section
namespace ProphetSeparation.EPTAS
open Finset Online Flags

namespace Prep

/-- Store integer CDFs at the left endpoint of each interval. -/
def intervals (c : ℕ → List ℕ) : ℕ → List ℕ → Grid
  | _, [] => []
  | x, y :: ys => (y, c x) :: intervals c y ys

section Grid
variable {n d : ℕ} {I : Instance n} {c : ℕ → List ℕ}

private abbrev Draws (I : Instance n) := ↥(Fintype.piFinset fun i ↦ (I i).support)

private noncomputable def weight (ω : Draws I) := ∏ i, (I i).mass (ω.val i)

private theorem integrate (I : Instance n) (f : (Fin n → ℝ) → ℝ) :
    ∑ ω : Draws I, weight ω * f ω.val = joint I f := by
  unfold weight joint Draws
  exact sum_coe_sort (Fintype.piFinset fun i ↦ (I i).support)
    (fun w ↦ (∏ i, (I i).mass (w i)) * f w)

private theorem productTail (I : Instance n) {t : ℝ} (ht : 0 ≤ t) :
    joint I (fun w ↦ if best w ≤ t then 1 else 0) =
      ∏ i, (I i).mean (fun v ↦ if v ≤ t then 1 else 0) := by
  rw [← joint_prod I (fun _ v ↦ if v ≤ t then 1 else 0)]
  congr 1
  funext w
  rw [Fintype.prod_ite_zero]
  simp only [prod_const_one]
  have he : best w ≤ t ↔ ∀ i, w i ≤ t := by
    unfold best
    split
    · simp [sup'_le_iff]
    next h =>
      exact iff_of_true ht (fun i ↦ (h ⟨i,mem_univ _⟩).elim)
  simp [he]

private theorem scaleGrid (hd : 0 < d) (marks : List ℕ)
    (hm : ∀ i v, v ∈ (I i).support → ∃ a ∈ marks, v = (a : ℝ) / d)
    (hc : ∀ x, (c x).length = n ∧ (∀ a ∈ c x, a ≤ d) ∧
      ((c x).prod : ℝ) / (d : ℝ)^n =
        ∏ i, (I i).mean (fun v ↦ if v ≤ (x : ℝ)/d then 1 else 0)) :
    (scale d d n (intervals c 0 (marks.insertionSort (· ≤ ·)))).real = prophet I := by
  classical
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hb (ω : Draws I) : ∃ a, (a = 0 ∨ a ∈ marks) ∧ best ω.val = (a : ℝ)/d := by
    unfold best
    split
    next h =>
      obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' h ω.val
      obtain ⟨a,ha,he⟩ := hm i _ (Fintype.mem_piFinset.mp ω.property i)
      exact ⟨a,.inr ha,hi.trans he⟩
    · exact ⟨0,.inl rfl,by simp⟩
  choose X hX hx using hb
  have hp : ∑ ω : Draws I, weight ω = 1 := by
    simpa using (integrate I (fun _ ↦ 1)).trans (joint_one I)
  have hcdf (x : ℕ) :
      (∑ ω : Draws I, if X ω ≤ x then weight ω else 0) = ((c x).prod : ℝ) / (d : ℝ)^n := by
    rw [(hc x).2.2, ← productTail I (by positivity), ← integrate]
    refine sum_congr rfl fun ω _ ↦ ?_
    simp [hx, div_le_div_iff_of_pos_right hd']
  have model (ys : List ℕ) (x : ℕ) (hs : (x :: ys).Pairwise (· ≤ ·))
      (hy : ∀ ω, x < X ω → X ω ∈ ys) : Models n d weight X x (intervals c x ys) := by
    induction ys generalizing x with
    | nil =>
      exact fun ω ↦ le_of_not_gt fun h ↦ List.not_mem_nil (hy ω h)
    | cons y ys ih =>
      obtain ⟨hl,ht⟩ := List.pairwise_cons.mp hs
      have hxy := hl y List.mem_cons_self
      refine ⟨hxy, ?_, (hc x).1, (hc x).2.1, hcdf x, ih y ht ?_⟩
      · intro ω h
        rcases List.mem_cons.mp (hy ω h) with he | hm'
        · exact he.ge
        · exact (List.pairwise_cons.mp ht).1 _ hm'
      · intro ω h
        exact (List.mem_cons.mp (hy ω (hxy.trans_lt h))).resolve_left h.ne'
  have hg := model (marks.insertionSort (· ≤ ·)) 0
    (List.pairwise_cons.mpr ⟨fun _ _ ↦ Nat.zero_le _, List.pairwise_insertionSort ..⟩)
    (fun ω h ↦ (List.mem_insertionSort _).mpr ((hX ω).resolve_left h.ne'))
  rw [scale_eq hd hd hp hg, prophet, ← integrate]
  simp only [hx]

end Grid

variable (x : ListedInput)

/-- Flatten the input in label order, keeping every occurrence. -/
def atoms := x.rows.flatten

/-- One unit for all marks and probabilities. -/
def unitDen := ((atoms x).map fun a ↦ a.mark.den * a.prob.den).prod

/-- Clear a denominator dividing d. -/
def units (d : ℕ) (a : RatPair) := a.num * (d / a.den)

/-- Integer expectation numerator, with mark supplied in integer units. -/
def moment (d : ℕ) (r : List Atom) (f : ℕ → ℕ) :=
  (r.map fun a ↦ units d a.prob * f (units d a.mark)).sum

/-- Pointwise CDF counts. -/
def counts (d t : ℕ) := List.ofFn fun i : Fin x.n ↦
  moment d (x.row i) (fun v ↦ if v ≤ t then 1 else 0)

/-- All breakpoints in order, with zero as the initial left endpoint. -/
def grid (d : ℕ) :=
  let marks := (atoms x).map fun a ↦ units d a.mark
  intervals (counts x d) 0 (marks.insertionSort (· ≤ ·))

/-- Normalization in the original input units. -/
def benchmark (d : ℕ) := scale d d x.n (grid x d)

def Clears (d : ℕ) : Prop :=
  0 < d ∧ ∀ i a, a ∈ x.row i → a.mark.den ∣ d ∧ a.prob.den ∣ d

theorem mem_atoms {a : Atom} : a ∈ atoms x ↔ ∃ i, a ∈ x.row i := by
  rw [atoms, List.mem_flatten]
  constructor
  · rintro ⟨r,hr,ha⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨i,ha⟩
  · rintro ⟨i,hi⟩
    exact ⟨_,List.get_mem x.rows i,hi⟩

theorem clears (h : x.Valid) : Clears x (unitDen x) := by
  constructor
  · apply List.prod_pos
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    obtain ⟨i,hi⟩ := (mem_atoms x).mp ha
    exact Nat.mul_pos (h.den i a hi).1 (h.den i a hi).2
  · intro i a ha
    have hp : a.mark.den * a.prob.den ∣ unitDen x :=
      List.dvd_prod (List.mem_map.mpr ⟨a,(mem_atoms x).mpr ⟨i,ha⟩,rfl⟩)
    exact ⟨dvd_trans (dvd_mul_right ..) hp, dvd_trans (dvd_mul_left ..) hp⟩

variable {x} {d : ℕ}

theorem units_eq {a : RatPair} (hd : 0 < d) (ha : a.den ∣ d) :
    (units d a : ℝ) / d = a.real := by
  have hp := Nat.pos_of_dvd_of_pos ha hd
  rw [units, RatPair.real, div_eq_div_iff (by positivity) (by positivity)]
  norm_cast
  rw [mul_assoc, Nat.div_mul_cancel ha]

theorem moment_eq (h : x.Valid) (hc : Clears x d) (i : Fin x.n)
    (f : ℕ → ℕ) (u : ℕ) (g : ℝ → ℝ)
    (hf : ∀ v, (f v : ℝ) / u = g ((v : ℝ)/d)) :
    (moment d (x.row i) f : ℝ) / (d*u : ℝ) = (x.I h i).mean g := by
  rw [x.mean h]
  unfold moment
  have ha := hc.2 i
  generalize x.row i = r at ha ⊢
  induction r with
  | nil => simp
  | cons a r ih =>
    obtain ⟨hm,hp⟩ := ha a List.mem_cons_self
    specialize ih (fun b hb ↦ ha b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, add_div, ih]
    rw [← div_mul_div_comm, units_eq hc.1 hp, hf, units_eq hc.1 hm]

theorem counts_le (h : x.Valid) (hc : Clears x d) (t : ℕ) :
    ∀ a ∈ counts x d t, a ≤ d := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  have hd := hc.1
  have he := moment_eq h hc i (fun v ↦ if v ≤ t then 1 else 0) 1
    (fun v ↦ if v ≤ (t : ℝ)/d then 1 else 0)
    (by intro v; simp [div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < d)])
  rw [Nat.cast_one, mul_one] at he
  have hb : (x.I h i).mean (fun v ↦ if v ≤ (t : ℝ)/d then 1 else 0) ≤ 1 := by
    apply le_trans _ (x.I h i).total.le
    apply sum_le_sum
    intro v hv
    dsimp only
    split <;> simp [(x.I h i).mass_nonneg v hv]
  have := (div_le_one (by positivity : (0:ℝ) < d)).mp (he.trans_le hb)
  exact_mod_cast this

theorem benchmark_eq (h : x.Valid) (hc : Clears x d) :
    (benchmark x d).real = prophet (x.I h) := by
  unfold benchmark grid
  apply scaleGrid hc.1
  · intro i v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact ⟨_,List.mem_map.mpr ⟨a,(mem_atoms x).mpr ⟨i,ha⟩,rfl⟩,
      (units_eq hc.1 (hc.2 i a ha).1).symm⟩
  · intro t
    refine ⟨List.length_ofFn,counts_le h hc t,?_⟩
    have hd := hc.1
    simp only [counts, Fin.prod_ofFn, Nat.cast_prod]
    have he (i : Fin x.n) := moment_eq h hc i (fun v ↦ if v ≤ t then 1 else 0) 1
      (fun v ↦ if v ≤ (t : ℝ)/d then 1 else 0)
      (by intro v; simp [div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < d)])
    simp only [← he, Nat.cast_one, mul_one, prod_div_distrib, prod_const, card_univ,
      Fintype.card_fin]

/-- Compare unreduced pairs by cross multiplication. -/
def below (a b : RatPair) := decide (a.num * b.den < b.num * a.den)

/-- Integer ceiling by one division. -/
def up (a b : ℕ) := (a + b - 1) / b

/-- Raw fraction for the error scale. -/
def eta (x : ListedInput) : RatPair := ⟨x.acc.num,100*x.acc.den⟩

/-- Length of the fallback scan. -/
def depth (x : ListedInput) := up (4 * (eta x).den) (eta x).num

/-- The fallback at index j, in original units. -/
def quoteAt (x : ListedInput) (m : Fraction) (j : ℕ) : RatPair :=
  ⟨(depth x - j) * ((eta x).num * m.num), (eta x).den * m.den⟩

/-- Powers are explicit linear multiplication loops. -/
def limit (x : ListedInput) (j : ℕ) : RatPair :=
  ⟨(List.replicate (10*j) (eta x).den).prod, (List.replicate (10*j) (eta x).num).prod⟩

/-- Total expected number of strict exceedances. -/
def tails (x : ListedInput) (d : ℕ) (q : RatPair) : RatPair :=
  ⟨(List.ofFn fun i : Fin x.n ↦ moment d (x.row i)
    (fun v ↦ if q.num * d < v * q.den then 1 else 0)).sum, d⟩

/-- Test both the upper bound and the strict jump (or the final price). -/
def test (x : ListedInput) (d : ℕ) (m : Fraction) (j : ℕ) :=
  let q := quoteAt x m j
  !below (limit x j) (tails x d q) &&
    (q.num == 0 || below (limit x (j+1)) (tails x d (quoteAt x m (j+1))))

/-- First successful price index, with an empty-search default. -/
def search (x : ListedInput) (d : ℕ) (m : Fraction) :=
  ((List.range (depth x + 1)).find? (test x d m)).getD 0

/-- Excess above q in units of 1/(d² q.den). -/
def excess (r : List Atom) (d : ℕ) (q : RatPair) : RatPair :=
  ⟨moment d r (fun v ↦ v * q.den - q.num * d), d * (d * q.den)⟩

/-- Gain threshold in input units. -/
def gate (x : ListedInput) (m : Fraction) : RatPair :=
  ⟨(eta x).num^5 * m.num, (eta x).den^5 * m.den⟩

/-- One test for every label. -/
def labels (x : ListedInput) (d : ℕ) (m : Fraction) (q : RatPair) :=
  ((List.finRange x.n).filter fun i ↦
    below (gate x m) (excess (x.row i) d q)).map Fin.val

/-- Number of positions reserved for fallback. -/
def reserve (x : ListedInput) (j : ℕ) (q : RatPair) :=
  if q.num = 0 then 0 else
    let a := limit x j
    up ((eta x).num^7 * a.den * x.n) ((eta x).den^7 * a.num)

/-- Capped minimum over the strict upper support set. -/
def select (r : RatPair) : List Atom → RatPair → RatPair
  | [], q => q
  | a :: l, q =>
    let z := select r l q
    if below r a.mark && below a.mark z then a.mark else z

/-- Suffix price. No sorting is needed for this pass. -/
def suffix (x : ListedInput) (m : Fraction) (j : ℕ) :=
  let q := quoteAt x m j
  if q.num = 0 then q else select (quoteAt x m (j+1)) (atoms x) q

variable {a b : RatPair} {m : Fraction} {j : ℕ}

theorem below_eq (ha : 0 < a.den) (hb : 0 < b.den) :
    below a b = true ↔ a.real < b.real := by
  rw [below, decide_eq_true_eq, RatPair.real, RatPair.real,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_cast

theorem up_eq (a b : ℕ) (hb : 0 < b) : up a b = ⌈(a : ℝ)/b⌉₊ := by
  apply eq_of_forall_ge_iff
  intro k
  rw [up, ← Nat.ceilDiv_eq_add_pred_div, ceilDiv_le_iff_le_mul hb,
    Nat.ceil_le, div_le_iff₀ (by positivity), mul_comm]
  norm_cast

theorem eta_eq (x : ListedInput) : (eta x).real = x.eps / 100 := by
  simp only [RatPair.real, eta, ListedInput.eps, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_comm, div_mul_eq_div_div]

theorem eta_pos (h : x.Valid) : 0 < (eta x).den := by
  exact Nat.mul_pos (by decide) (h.acc_pos.trans h.acc_lt)

theorem depth_eq (h : x.Valid) : depth x = levels (x.eps/100) := by
  rw [depth, up_eq _ (eta x).num h.acc_pos, levels, ← eta_eq, RatPair.real, div_div_eq_mul_div]
  simp

theorem quote_eq (h : x.Valid) (m : Fraction) (j : ℕ) :
    (quoteAt x m j).real = price (x.eps/100) m.real j := by
  rw [quoteAt, price, depth_eq h, ← eta_eq]
  simp only [RatPair.real, Fraction.real, Nat.cast_mul]
  rw [div_mul_div_comm, ← mul_div_assoc]

theorem limit_eq (x : ListedInput) (j : ℕ) : (limit x j).real = cap (x.eps/100) j := by
  rw [cap, base, ← eta_eq, RatPair.real, limit, RatPair.real, div_div_eq_mul_div,
    one_mul, ← pow_mul, div_pow]
  simp [List.prod_replicate]

theorem limit_pos (h : x.Valid) (j : ℕ) : 0 < (limit x j).den ∧ 0 < (limit x j).num := by
  have hp : 0 < (eta x).num := h.acc_pos
  have hd := eta_pos h
  simp only [limit, List.prod_replicate]
  constructor <;> positivity

theorem quote_pos (h : x.Valid) (hp : 0 < m.den) (j : ℕ) :
    0 < (quoteAt x m j).den := by
  exact Nat.mul_pos (eta_pos h) hp

theorem zero_iff (ha : 0 < a.den) : a.num = 0 ↔ a.real = 0 := by
  simp [RatPair.real,ha.ne']

theorem tails_eq (h : x.Valid) (hc : Clears x d) (ha : 0 < a.den) :
    (tails x d a).real = Scan.count (x.I h) a.real := by
  have hd := hc.1
  simp only [tails, RatPair.real, Fin.sum_ofFn, Nat.cast_sum, sum_div, Scan.count]
  apply sum_congr rfl
  intro i _
  have he := moment_eq h hc i (fun v ↦ if a.num * d < v * a.den then 1 else 0)
    1 (fun v ↦ if a.real < v then 1 else 0) (by
      intro v
      simp [RatPair.real, div_lt_div_iff₀ (by positivity : (0:ℝ) < a.den)
        (by positivity : (0:ℝ) < d), ← Nat.cast_mul])
  simpa [tail, RatPair.real] using! he

theorem next_eq (h : x.Valid) (hp : 0 < m.den) (hne : (quoteAt x m j).num ≠ 0) :
    (quoteAt x m (j+1)).real = (quoteAt x m j).real - x.eps/100*m.real := by
  have hn := mt (zero_iff (quote_pos h hp j)).mpr hne
  rw [quote_eq h,price] at hn
  have hj : j+1 ≤ levels (x.eps/100) := by
    by_contra! hh
    exact hn (by simp [Nat.sub_eq_zero_of_le (show levels (x.eps/100) ≤ j by omega)])
  rw [quote_eq h,quote_eq h,price,price,Nat.cast_sub hj,
    Nat.cast_sub (show j ≤ levels (x.eps/100) by omega),Nat.cast_succ]
  ring

theorem test_iff (h : x.Valid) (hc : Clears x d) (hp : 0 < m.den)
    (hm : m.real = prophet (x.I h)) (hj : j ≤ depth x) :
    test x d m j = true ↔ Success (x.I h) (x.eps/100) j := by
  have hq := quote_pos h hp j
  have ht : 0 < (tails x d (quoteAt x m j)).den := hc.1
  have ht' : 0 < (tails x d (quoteAt x m (j+1))).den := hc.1
  have hJ := hj.trans_eq (depth_eq h)
  have he := (quote_eq h m j).trans (congrArg (fun z ↦ price (x.eps/100) z j) hm)
  have hc' : cap (x.eps/100) (j+1) = base (x.eps/100) * cap (x.eps/100) j :=
    pow_succ' _ _
  simp only [test, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq,
    ← Bool.not_eq_true, below_eq (limit_pos h j).1 ht,
    below_eq (limit_pos h (j+1)).1 ht', not_lt, limit_eq, hc', tails_eq h hc hq,
    tails_eq h hc (quote_pos h hp (j+1)), Success, hJ, true_and]
  by_cases hz : (quoteAt x m j).num = 0
  · simp [hz, ← he, (zero_iff hq).mp hz]
  · rw [next_eq h hp hz, zero_iff hq, he, hm]

theorem search_le (x : ListedInput) (d : ℕ) (m : Fraction) : search x d m ≤ depth x := by
  unfold search
  cases he : (List.range (depth x + 1)).find? (test x d m) with
  | none => exact Nat.zero_le _
  | some i => exact Nat.le_of_lt_succ (List.mem_range.mp (List.mem_of_find?_eq_some he))

theorem search_eq (h : x.Valid) (hc : Clears x d) (hp : 0 < m.den)
    (hm : m.real = prophet (x.I h)) (ho : 0 < prophet (x.I h)) :
    Success (x.I h) (x.eps/100) (search x d m) := by
  unfold search
  cases he : (List.range (depth x + 1)).find? (test x d m) with
  | none =>
    obtain ⟨i,hi⟩ := scan_success (div_pos (x.eps_pos h) (by norm_num : (0:ℝ) < 100)) ho
    have hj := hi.1.trans_eq (depth_eq h).symm
    exact (List.find?_eq_none.mp he i (List.mem_range.mpr (Nat.lt_succ_of_le hj))
      ((test_iff h hc hp hm hj).mpr hi)).elim
  | some i =>
    have hi := Nat.le_of_lt_succ (List.mem_range.mp (List.mem_of_find?_eq_some he))
    exact (test_iff h hc hp hm hi).mp (List.find?_some he)

theorem reserve_eq (h : x.Valid) (j : ℕ) (ha : 0 < a.den) :
    reserve x j a = reserveSize x.n (x.eps/100) (cap (x.eps/100) j) a.real := by
  unfold reserve reserveSize
  simp only [zero_iff ha]
  split
  · rfl
  · have hd := eta_pos h
    have hp := (limit_pos h j).2
    rw [up_eq _ _ (by positivity), share, ← limit_eq, ← eta_eq]
    simp only [RatPair.real, Nat.cast_mul, Nat.cast_pow, div_pow, div_div_eq_mul_div,
      div_mul_eq_mul_div, div_div]

theorem excess_eq (h : x.Valid) (hc : Clears x d) (ha : 0 < a.den) (i : Fin x.n) :
    (excess (x.row i) d a).real = gain (x.I h i) a.real := by
  have hd := hc.1
  simp only [excess, RatPair.real, Nat.cast_mul, gain]
  rw [← Nat.cast_mul d a.den]
  apply moment_eq h hc
  intro v
  rw [Nat.cast_mul]
  by_cases hv : a.num*d ≤ v*a.den
  · have hh : (a.num : ℝ)/a.den ≤ (v : ℝ)/d := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast hv
    rw [max_eq_left hh, Nat.cast_sub hv, Nat.cast_mul, Nat.cast_mul]
    field_simp
  · have hh : (v : ℝ)/d ≤ (a.num : ℝ)/a.den := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast le_of_not_ge hv
    rw [max_eq_right hh, Nat.sub_eq_zero_of_le (le_of_not_ge hv)]
    simp

theorem labels_nodup (x : ListedInput) (d : ℕ) (m : Fraction) (q : RatPair) :
    (labels x d m q).Nodup := by
  exact ((List.nodup_finRange _).filter _).map Fin.val_injective

theorem labels_eq (h : x.Valid) (hc : Clears x d) (hp : 0 < m.den)
    (hm : m.real = prophet (x.I h)) (ha : 0 < a.den) :
    (labels x d m a).toFinset = (designated (x.I h) (x.eps/100) a.real).image Fin.val := by
  have hd := hc.1
  have hs := eta_pos h
  have hg : 0 < (gate x m).den := Nat.mul_pos (pow_pos hs _) hp
  have he (i : Fin x.n) : 0 < (excess (x.row i) d a).den :=
    Nat.mul_pos hd (Nat.mul_pos hd ha)
  have ht : (gate x m).real = (x.eps/100)^5 * prophet (x.I h) := by
    rw [← hm, ← eta_eq]
    simp only [gate, RatPair.real, Fraction.real, Nat.cast_mul, Nat.cast_pow,
      div_pow, div_mul_div_comm]
  ext k
  simp only [labels, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, below_eq hg (he _), ht, excess_eq h hc ha, designated, mem_image, mem_filter,
    mem_univ]

theorem select_source (r q : RatPair) (l : List Atom) :
    select r l q = q ∨ ∃ a ∈ l, select r l q = a.mark ∧ below r a.mark := by
  induction l with
  | nil => exact .inl rfl
  | cons z l ih =>
    rw [select]
    split
    next h => exact .inr ⟨z,List.mem_cons_self,rfl,(Bool.and_eq_true ..).mp h |>.1⟩
    next =>
      rcases ih with he | ⟨a,ha,he,hb⟩
      · exact .inl he
      · exact .inr ⟨a,List.mem_cons_of_mem _ ha,he,hb⟩

theorem select_pos {l : List Atom} (r : RatPair) (ha : 0 < a.den)
    (hl : ∀ z ∈ l, 0 < z.mark.den) : 0 < (select r l a).den := by
  rcases select_source r a l with he | ⟨z,hz,he,_⟩
  · rwa [he]
  · rw [he]
    exact hl z hz

theorem select_le {l : List Atom} (hr : 0 < b.den) (ha : 0 < a.den)
    (hl : ∀ z ∈ l, 0 < z.mark.den) :
    (select b l a).real ≤ a.real ∧
    ∀ z ∈ l, b.real < z.mark.real → (select b l a).real ≤ z.mark.real := by
  induction l with
  | nil => simp [select]
  | cons z l ih =>
    have hz := hl z List.mem_cons_self
    have ht (w) (hw : w ∈ l) := hl w (List.mem_cons_of_mem _ hw)
    obtain ⟨h1,h2⟩ := ih ht
    rw [select]
    split
    next h =>
      have he := (below_eq hz (select_pos b ha ht)).mp ((Bool.and_eq_true ..).mp h).2
      refine ⟨he.le.trans h1,?_⟩
      intro w hw h
      rcases List.mem_cons.mp hw with rfl | hw
      · exact le_rfl
      · exact he.le.trans (h2 w hw h)
    next h =>
      refine ⟨h1,?_⟩
      intro w hw hh
      rcases List.mem_cons.mp hw with rfl | hw
      · exact le_of_not_gt fun e ↦ h ((Bool.and_eq_true ..).mpr
          ⟨(below_eq hr hz).mpr hh,(below_eq hz (select_pos b ha ht)).mpr e⟩)
      · exact h2 w hw hh

theorem mem_supports (h : x.Valid) (v : ℝ) :
    v ∈ supports (x.I h) ↔ ∃ a ∈ atoms x, a.mark.real = v := by
  simp only [supports,mem_biUnion,mem_univ,true_and,x.support h,List.mem_toFinset,
    List.mem_map,mem_atoms]
  aesop

theorem atoms_pos (h : x.Valid) : ∀ z ∈ atoms x, 0 < z.mark.den := by
  intro z hz
  obtain ⟨i,hi⟩ := (mem_atoms x).mp hz
  exact (h.den _ _ hi).1

theorem select_eq (h : x.Valid) (hr : 0 < b.den) (ha : 0 < a.den) :
    (select b (atoms x) a).real = suffixPrice (x.I h) a.real b.real := by
  have hp := atoms_pos h
  obtain ⟨hu,hl⟩ := select_le hr ha hp
  apply le_antisymm
  · apply le_min'
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact hu
    obtain ⟨hs,ht⟩ := mem_filter.mp hv
    obtain ⟨z,hz,rfl⟩ := (mem_supports h v).mp hs
    exact hl z hz ht
  · apply min'_le
    rcases select_source b a (atoms x) with he | ⟨z,hz,he,ht⟩
    · rw [he]
      exact mem_insert_self ..
    rw [he]
    exact mem_insert_of_mem (mem_filter.mpr
      ⟨(mem_supports h _).mpr ⟨z,hz,rfl⟩,(below_eq hr (hp _ hz)).mp ht⟩)

theorem suffix_pos (h : x.Valid) (hp : 0 < m.den) (j : ℕ) :
    0 < (suffix x m j).den := by
  unfold suffix
  dsimp only
  split
  · exact quote_pos h hp j
  · exact select_pos _ (quote_pos h hp j) (atoms_pos h)

theorem suffix_eq (h : x.Valid) (hp : 0 < m.den) (hm : m.real = prophet (x.I h)) (j : ℕ) :
    (suffix x m j).real = cutoff (x.I h) (x.eps/100) (quoteAt x m j).real := by
  have hq := quote_pos h hp j
  by_cases hz : (quoteAt x m j).num = 0
  · simp [suffix,cutoff,hz,(zero_iff hq).mp hz]
  · simp only [suffix,hz,ite_false,cutoff,mt (zero_iff hq).mpr hz,
      select_eq h (quote_pos h hp (j+1)) hq,next_eq h hp hz,hm]

/-! ## Preprocessing specification -/

/-- Width of structural slots, independent of the arithmetic charges. -/
def width (x : ListedInput) := (x.bits + depth x + 100)^4

/-- The zero-scale branch skips the search. -/
def chooseIndex (x : ListedInput) (d : ℕ) (m : Fraction) :=
  if m.num = 0 then 0 else search x d m

/-- Store a pair whose arithmetic has already been charged. -/
def storePair (q : RatPair) : Fraction := ⟨q.num,q.den,batch 2 (max q.num.size q.den.size + 1)⟩

end Prep

/-- Measured inputs to the flag table. Both kinds of atoms use denominator d. -/
structure Fields where
  d : ℕ
  m : Fraction
  j : ℕ
  q : Fraction
  t : Fraction
  b : ℕ
  flags : List ℕ

/-- A completed preprocessing run and its charge. -/
structure Prepared extends Fields where
  bill : Bill

open Prep

/-- Declarative specification. The implementation is `measuredRun`. -/
def plan (x : ListedInput) : Fields :=
  let d := unitDen x
  let m := benchmark x d
  let j := chooseIndex x d m
  let p := quoteAt x m j
  let q := storePair p
  let t := storePair (suffix x m j)
  ⟨d,m,j,q,t,reserve x j p,labels x d m p⟩

variable {x : ListedInput}

/-- Both kinds of input denominators divide the single computed denominator. -/
private theorem plan_d (h : x.Valid) :
    0 < (plan x).d ∧ ∀ i a, a ∈ x.row i →
      a.mark.den ∣ (plan x).d ∧ a.prob.den ∣ (plan x).d := by
  exact clears x h

/-- Exact maximum, including the zero instance. -/
private theorem plan_scale (h : x.Valid) : (plan x).m.real = prophet (x.I h) := by
  exact benchmark_eq h (clears x h)

/-- Every returned fraction has a positive denominator. -/
private theorem plan_pos (h : x.Valid) :
    0 < (plan x).m.den ∧ 0 < (plan x).q.den ∧ 0 < (plan x).t.den := by
  have hp : 0 < (benchmark x (unitDen x)).den := write_pos _ _
  exact ⟨hp,quote_pos h hp (plan x).j,suffix_pos h hp (plan x).j⟩

/-- The computed fallback and flags satisfy the finite policy hypotheses. -/
private theorem plan_spec (h : x.Valid) (hm : 0 < prophet (x.I h)) :
    let z := plan x
    let η := x.eps/100
    Success (x.I h) η z.j ∧ z.q.real = price η (prophet (x.I h)) z.j ∧
      z.t.real = cutoff (x.I h) η z.q.real ∧ z.b = reserveSize x.n η (cap η z.j) z.q.real ∧
      z.flags.Nodup ∧ z.flags.toFinset = (designated (x.I h) η z.q.real).image Fin.val := by
  let d := unitDen x
  let m := benchmark x d
  let j := chooseIndex x d m
  have hc : Clears x d := clears x h
  have hp : 0 < m.den := (plan_pos h).1
  have he : m.real = prophet (x.I h) := plan_scale h
  have hn : m.num ≠ 0 := by
    intro hz
    rw [← he,Fraction.real,hz] at hm
    simp at hm
  have hj : j = search x d m := by simp [j,chooseIndex,hn]
  have hq := quote_pos h hp j
  refine ⟨?_,?_,suffix_eq h hp he j,reserve_eq h j hq,labels_nodup x d m (quoteAt x m j),
    labels_eq h hc hp he hq⟩
  · change Success _ _ j
    rw [hj]
    exact search_eq h hc hp he hm
  · exact (quote_eq h m j).trans (congrArg (fun z ↦ price (x.eps/100) z j) he)

namespace Prep

section Width

variable {a b u v : ℕ}

private theorem times (ha : a.size ≤ u) (hb : b.size ≤ v) : (a*b).size ≤ u+v := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp ha) (Nat.size_le.mp hb)

private theorem plus (ha : a.size ≤ u) (hb : b.size ≤ u) : (a+b).size ≤ u+1 := by
  rw [Nat.size_le, pow_succ, mul_two]
  exact Nat.add_lt_add (Nat.size_le.mp ha) (Nat.size_le.mp hb)

private theorem self (a : ℕ) : a.size ≤ a := by
  exact Nat.size_le.mpr Nat.lt_two_pow_self

private theorem bank (r : List Atom) :
    r.length ≤ listBits Atom.bits r ∧
    2 * (r.map fun a : Atom ↦ a.mark.den * a.prob.den).prod.size ≤ listBits Atom.bits r + 1 := by
  induction r with
  | nil => simp [listBits]
  | cons a r ih =>
    rw [List.length_cons, listBits, List.map_cons, List.prod_cons]
    have hs := times (times (le_refl a.mark.den.size) (le_refl a.prob.den.size))
      (le_refl (r.map fun z : Atom ↦ z.mark.den * z.prob.den).prod.size)
    unfold Atom.bits RatPair.bits wordBits at *
    omega

private theorem bankRows (rs : List (List Atom)) :
    rs.flatten.length ≤ listBits (listBits Atom.bits) rs ∧
    2 * (rs.flatten.map fun a : Atom ↦ a.mark.den * a.prob.den).prod.size ≤
      listBits (listBits Atom.bits) rs + 2 := by
  induction rs with
  | nil => simp [listBits]
  | cons r rs ih =>
    have hr := bank r
    rw [List.flatten_cons, List.length_append, listBits, List.map_append, List.prod_append]
    have hs := times (le_refl (r.map fun z : Atom ↦ z.mark.den * z.prob.den).prod.size)
      (le_refl (rs.flatten.map fun z : Atom ↦ z.mark.den * z.prob.den).prod.size)
    omega

theorem data (x : ListedInput) :
    (atoms x).length ≤ x.bits ∧ 2*(unitDen x).size ≤ x.bits := by
  have hb := bankRows x.rows
  unfold ListedInput.bits unitDen atoms RatPair.bits wordBits
  omega

theorem atomBits (x : ListedInput) (a : Atom) (ha : a ∈ atoms x) :
    2*a.mark.num.size ≤ x.bits ∧ 2*a.mark.den.size ≤ x.bits ∧
    2*a.prob.num.size ≤ x.bits ∧ 2*a.prob.den.size ≤ x.bits := by
  obtain ⟨i,hi⟩ := (mem_atoms x).mp ha
  have hb := x.atom_bits_le i a hi
  unfold Atom.bits RatPair.bits wordBits at hb
  omega

theorem cleared (x : ListedInput) (a : Atom) (ha : a ∈ atoms x) :
    (units (unitDen x) a.mark).size ≤ x.bits ∧ (units (unitDen x) a.prob).size ≤ x.bits := by
  have hd := (data x).2
  have hb := atomBits x a ha
  constructor
  · exact (times (le_refl a.mark.num.size)
      (Nat.size_le_size (Nat.div_le_self (unitDen x) a.mark.den))).trans (by omega)
  · exact (times (le_refl a.prob.num.size)
      (Nat.size_le_size (Nat.div_le_self (unitDen x) a.prob.den))).trans (by omega)

private theorem intervalFits {n w : ℕ} {c : ℕ → List ℕ} (l : List ℕ) (t : ℕ)
    (hl : ∀ y ∈ l, y.size ≤ w)
    (hc : ∀ z, (c z).length = n ∧ ∀ a ∈ c z, a.size ≤ w) :
    GridFits n w (intervals c t l) ∧ (intervals c t l).length = l.length := by
  induction l generalizing t with
  | nil => simp [GridFits,intervals]
  | cons y l ih =>
    obtain ⟨hg,he⟩ := ih y fun z hz ↦ hl z (List.mem_cons_of_mem _ hz)
    rw [intervals]
    refine ⟨?_,by simp [he]⟩
    intro a b hm
    rcases List.mem_cons.mp hm with hm | hm
    · cases hm
      exact ⟨hl _ List.mem_cons_self,hc t⟩
    exact hg a b hm

theorem gridFits (h : x.Valid) :
    GridFits x.n x.bits (grid x (unitDen x)) ∧ (grid x (unitDen x)).length ≤ x.bits := by
  have hd : (unitDen x).size ≤ x.bits := by have := (data x).2; omega
  unfold grid
  dsimp only
  refine (intervalFits _ _ ?_ ?_).imp id ?_
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ((List.mem_insertionSort _).mp hy)
    exact (cleared x a ha).1
  · intro z
    exact ⟨List.length_ofFn,fun a ha ↦ (Nat.size_le_size
      (counts_le h (clears x h) z a ha)).trans hd⟩
  · intro he
    rw [he,List.length_insertionSort,List.length_map]
    exact (data x).1

theorem measured (h : x.Valid) :
    (benchmark x (unitDen x)).Fits (x.bits*(5*x.bits+8)+3*x.bits+7)
      (x.bits*x.bits+2*x.bits+1) := by
  have hd : (unitDen x).size ≤ x.bits := by have := (data x).2; omega
  have hw := (Nat.size_pos.mpr (clears x h).1).trans_le hd
  obtain ⟨hg,hl⟩ := gridFits h
  have hs := scale_cost hg hw hd hd
  have hn := x.n_le_bits
  have hv : (grid x (unitDen x)).length*(5*x.n+8)+3*x.n+7 ≤
      x.bits*(5*x.bits+8)+3*x.bits+7 := by gcongr
  have hz : x.bits+(1+x.n*x.bits)+(grid x (unitDen x)).length ≤
      x.bits*x.bits+2*x.bits+1 := by
    have := Nat.mul_le_mul_right x.bits hn
    omega
  exact ⟨hs.visits.trans hv,hs.peak.trans (Nat.succ_le_succ hz),
    hs.num.trans hz,hs.den.trans hz⟩

end Width

/-- Bound for both fields of an unreduced pair. -/
def Fits (q : RatPair) (w : ℕ) := q.num.size ≤ w ∧ q.den.size ≤ w

/-- Base used for collecting polynomial bounds. -/
def span (x : ListedInput) := x.bits + depth x + 100

theorem etaFits (x : ListedInput) : Fits (eta x) (x.bits+100) := by
  have ha := x.acc_bits_le
  unfold RatPair.bits wordBits at ha
  exact ⟨show x.acc.num.size ≤ _ by omega,
    (times (self 100) (le_refl x.acc.den.size)).trans (by omega)⟩

theorem small (x : ListedInput) :
    x.bits*x.bits + 2*x.bits + 1 + (x.bits+100) + depth x ≤ span x ^ 2 := by
  simp only [span, pow_two, add_mul, mul_add]
  omega

theorem quoteFits (h : x.Valid) (j : ℕ) :
    Fits (quoteAt x (benchmark x (unitDen x)) j) (span x ^ 2) := by
  have hs := small x
  have hb := measured h
  have ha := etaFits x
  have hj := (self _).trans (Nat.sub_le (depth x) j)
  exact ⟨(times hj (times ha.1 hb.num)).trans (by omega),
    (times ha.2 hb.den).trans (by omega)⟩

theorem suffixFits (h : x.Valid) (j : ℕ) :
    Fits (suffix x (benchmark x (unitDen x)) j) (span x ^ 2) := by
  have hq := quoteFits h j
  unfold suffix
  dsimp only
  split
  · exact hq
  · rcases select_source (quoteAt x (benchmark x (unitDen x)) (j+1))
      (quoteAt x (benchmark x (unitDen x)) j) (atoms x) with he | ⟨z,hz,he,_⟩
    · rwa [he]
    rw [he]
    have hb := atomBits x z hz
    have hs := small x
    exact ⟨by omega,by omega⟩

end Prep

/-- Quadratic field widths, with a linear bound for the common denominator. -/
private theorem plan_width (h : x.Valid) :
    let z := plan x
    let v := (x.bits + levels (x.eps/100) + 100)^2
    z.d.size ≤ x.bits ∧ z.m.num.size ≤ v ∧ z.m.den.size ≤ v ∧
      z.q.num.size ≤ v ∧ z.q.den.size ≤ v ∧ z.t.num.size ≤ v ∧ z.t.den.size ≤ v := by
  rw [← depth_eq h]
  have hd : (unitDen x).size ≤ x.bits := by have := (data x).2; omega
  have hs := small x
  have hm := measured h
  have hq := quoteFits h (plan x).j
  have ht := suffixFits h (plan x).j
  have hw : x.bits*x.bits+2*x.bits+1 ≤ span x^2 := by omega
  exact ⟨hd,hm.num.trans hw,hm.den.trans hw,hq.1,hq.2,ht⟩

namespace Prep

/-! ## Intermediate arithmetic in the padded passes

Write B = span x. Inputs to the sum loops are bounded by a constant times
B². The lemmas cover *every* partial sum, by taking a shorter list.
Powers are bounded for all intermediate exponents. The last, largest
products are the two sides of a comparison. The product CDF integral
has its own measured bound, `measured`.
-/

theorem room (x : ListedInput) :
    100 ≤ span x ∧ x.bits ≤ span x ∧ depth x + 1 ≤ span x ∧ span x ≤ span x^2 ∧
    100 * span x^2 + 1 ≤ width x := by
  have hb : 100 ≤ span x := Nat.le_add_left _ _
  have hs : span x ≤ span x^2 := Nat.le_self_pow (by decide) _
  refine ⟨hb,by unfold span; omega,by unfold span; omega,hs,?_⟩
  change _ ≤ span x ^ 4
  rw [show 4 = 2+2 by rfl, pow_add]
  have hh : 10000 ≤ span x ^ 2 := by
    exact Nat.pow_le_pow_left hb 2
  have hu := Nat.mul_le_mul_right (span x^2) hh
  omega

private theorem power_size {a w : ℕ} (ha : a.size ≤ w) (e : ℕ) :
    (a^e).size ≤ e*w + 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (times ih ha).trans (by omega)

private theorem sum_size {r : List ℕ} {w : ℕ} (hr : ∀ a ∈ r, a.size ≤ w) :
    r.sum.size ≤ w+r.length := by
  induction r with
  | nil => simp
  | cons a r ih =>
    specialize ih (fun v hv ↦ hr v (List.mem_cons_of_mem _ hv))
    rw [List.sum_cons, List.length_cons, ← add_assoc]
    exact plus ((hr _ List.mem_cons_self).trans (Nat.le_add_right _ _)) ih

theorem power_bound {a e : ℕ} (ha : a.size ≤ span x) (he : e ≤ 10*(depth x+1)) :
    (a^e).size ≤ 11*span x^2 := by
  obtain ⟨hb,_,hj,hs,_⟩ := room x
  have hh : e * span x ≤ 10 * span x^2 := by
    rw [pow_two,← mul_assoc]
    exact Nat.mul_le_mul_right _ (he.trans (Nat.mul_le_mul_left _ hj))
  exact (power_size ha e).trans (by omega)

theorem limitFits (x : ListedInput) (i : ℕ) (hi : i ≤ depth x + 1) :
    Fits (limit x i) (11*span x^2) := by
  have hm : x.bits + 100 ≤ span x := by unfold span; omega
  have he := Nat.mul_le_mul_left 10 hi
  simp only [Fits,limit,List.prod_replicate]
  exact ⟨power_bound ((etaFits x).2.trans hm) he,
    power_bound ((etaFits x).1.trans hm) he⟩

theorem gateFits (h : x.Valid) :
    Fits (gate x (benchmark x (unitDen x))) (12*span x^2) := by
  have hm : x.bits + 100 ≤ span x := by unfold span; omega
  have he : 5 ≤ 10*(depth x+1) := by omega
  have hs := small x
  have hb := measured h
  exact ⟨(times (power_bound ((etaFits x).1.trans hm) he) hb.num).trans (by omega),
    (times (power_bound ((etaFits x).2.trans hm) he) hb.den).trans (by omega)⟩

theorem reserveFits (x : ListedInput) {j : ℕ} (hj : j ≤ depth x) (q : RatPair) :
    let a := limit x j
    let u := (eta x).num^7 * a.den * x.n
    let v := (eta x).den^7 * a.num
    u.size ≤ 23*span x^2 ∧ v.size ≤ 22*span x^2 ∧
    (u+v).size ≤ 24*span x^2 ∧ (reserve x j q).size ≤ 24*span x^2 := by
  have hm : x.bits + 100 ≤ span x := by unfold span; omega
  have he : 7 ≤ 10*(depth x+1) := by omega
  obtain ⟨hb,hl,_,hs,_⟩ := room x
  obtain ⟨hn,hd⟩ := limitFits x j (by omega)
  have hu := times (times (power_bound ((etaFits x).1.trans hm) he) hd)
    ((self _).trans x.n_le_bits)
  have hv := times (power_bound ((etaFits x).2.trans hm) he) hn
  have ht := plus hu (hv.trans (Nat.le_add_right _ x.bits))
  refine ⟨hu.trans (by omega),hv.trans (by omega),ht.trans (by omega),?_⟩
  unfold reserve
  split
  · simp
  · exact (Nat.size_le_size ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))).trans
      (ht.trans (by omega))

theorem momentFits (x : ListedInput) (r : List Atom) (hr : r.length ≤ x.bits)
    (hs : ∀ a ∈ r, a ∈ atoms x) (f : ℕ → ℕ)
    (hf : ∀ v : ℕ, v.size ≤ x.bits → (f v).size ≤ 2*span x^2) :
    (moment (unitDen x) r f).size ≤ 4*span x^2 := by
  obtain ⟨_,hl,_,hw,_⟩ := room x
  unfold moment
  apply le_trans (b := (x.bits + 2*span x^2) + (r.map fun a : Atom ↦
    units (unitDen x) a.prob * f (units (unitDen x) a.mark)).length)
  · apply sum_size
    intro u hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    obtain ⟨hm,hp⟩ := cleared x a (hs a ha)
    exact times hp (hf _ hm)
  rw [List.length_map]
  omega

theorem tailsFits (x : ListedInput) (q : RatPair) :
    Fits (tails x (unitDen x) q) (5*span x^2) := by
  obtain ⟨hb,hl,_,hw,_⟩ := room x
  have hd := (data x).2
  refine ⟨?_,show (unitDen x).size ≤ _ by omega⟩
  let f (i : Fin x.n) := moment (unitDen x) (x.row i)
    (fun v ↦ if q.num * unitDen x < v * q.den then 1 else 0)
  have he (i) : (f i).size ≤ 4*span x^2 := by
    apply momentFits x _ (x.row_length_le_bits i)
      (fun a ha ↦ (mem_atoms x).mpr ⟨i,ha⟩)
    intro v _
    split <;> simp only [Nat.size_one,Nat.size_zero] <;> omega
  have ht := sum_size (r := List.ofFn f) (w := 4*span x^2) (by
    intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    exact he i)
  rw [List.length_ofFn] at ht
  exact ht.trans (by have := x.n_le_bits; omega)

theorem excessFits (x : ListedInput) (i : Fin x.n) (q : RatPair) (hq : Fits q (span x^2)) :
    Fits (excess (x.row i) (unitDen x) q) (4*span x^2) := by
  obtain ⟨_,hl,_,hw,_⟩ := room x
  have hd := (data x).2
  constructor
  · simp only [excess]
    apply momentFits x _ (x.row_length_le_bits i)
      (fun a ha ↦ (mem_atoms x).mpr ⟨i,ha⟩)
    intro v hv
    exact (Nat.size_le_size (Nat.sub_le _ _)).trans ((times hv hq.2).trans (by omega))
  · have hu := le_refl (unitDen x).size
    exact (times hu (times hu hq.2)).trans (by omega)

/-- Data-path bounds for the padded instructions. `products` covers denominator
products. `row` covers both kinds of indicators as well as the excess.
`sum` covers the partial sums across labels. The comparison operands,
including the products in subtraction tests, fit by `binary`. -/
structure PassFits (x : ListedInput) : Prop where
  products : ∀ l, List.Sublist l (atoms x) →
    (l.map fun a : Atom ↦ a.mark.den * a.prob.den).prod.size ≤ x.bits
  clearedFields : ∀ a ∈ atoms x, (units (unitDen x) a.mark).size ≤ x.bits ∧
    (units (unitDen x) a.prob).size ≤ x.bits
  row : ∀ r : List Atom, r.length ≤ x.bits → (∀ a ∈ r, a ∈ atoms x) →
    ∀ f : ℕ → ℕ, (∀ v : ℕ, v.size ≤ x.bits → (f v).size ≤ 2*span x^2) →
      (moment (unitDen x) r f).size ≤ 4*span x^2
  sum : ∀ l : List ℕ, l.length ≤ x.n → (∀ a ∈ l, a.size ≤ 4*span x^2) →
    l.sum.size ≤ 5*span x^2
  powers : ∀ a e : ℕ, a.size ≤ span x → e ≤ 10*(depth x + 1) → (a^e).size ≤ 11*span x^2
  prices : ∀ j, Fits (quoteAt x (benchmark x (unitDen x)) j) (span x^2)
  caps : ∀ i, i ≤ depth x + 1 → Fits (limit x i) (11*span x^2)
  tails : ∀ q, Fits (Prep.tails x (unitDen x) q) (5*span x^2)
  gains : ∀ i q, Fits q (span x^2) → Fits (excess (x.row i) (unitDen x) q) (4*span x^2)
  threshold : Fits (gate x (benchmark x (unitDen x))) (12*span x^2)
  reserve : ∀ j, j ≤ depth x → ∀ q, (Prep.reserve x j q).size ≤ 24*span x^2
  binary : ∀ a b : ℕ, a.size ≤ 24*span x^2 → b.size ≤ 24*span x^2 →
    (a*b).size + 1 ≤ width x ∧ (a+b).size + 1 ≤ width x ∧
    (a-b).size + 1 ≤ width x ∧ (a/b).size + 1 ≤ width x

/-- No padded pass needs a wider register. -/
theorem pass_widths (h : x.Valid) : PassFits x := by
  obtain ⟨hb,hl,_,hs,hw⟩ := room x
  refine ⟨?_,cleared x,momentFits x,?_,fun _ _ ↦ power_bound,
    quoteFits h,limitFits x,tailsFits x,excessFits x,gateFits h,?_,?_⟩
  · intro l hsub
    have hd := (clears x h).1
    have hm := (hsub.map (fun a ↦ a.mark.den*a.prob.den)).prod_dvd_prod
    exact (Nat.size_le_size (Nat.le_of_dvd hd hm)).trans (by have := (data x).2; omega)
  · intro l hn hm
    have := x.n_le_bits
    exact (sum_size hm).trans (by omega)
  · intro j hj q
    exact (reserveFits x hj q).2.2.2
  · intro a b ha hb'
    have hp := times ha hb'
    have hu := plus ha hb'
    have hd := Nat.size_le_size (Nat.div_le_self a b)
    have ht := Nat.size_le_size (Nat.sub_le a b)
    omega

theorem index_le (x : ListedInput) (d : ℕ) (m : Fraction) :
    chooseIndex x d m ≤ depth x := by
  unfold chooseIndex
  split
  · exact Nat.zero_le _
  · exact search_le x d m

theorem label_bounds (x : ListedInput) (d : ℕ) (m : Fraction) (q : RatPair) :
    (labels x d m q).length ≤ x.n ∧ ∀ i ∈ labels x d m q, i < x.n := by
  unfold labels
  rw [List.length_map]
  constructor
  · exact List.length_filter_le .. |>.trans_eq List.length_finRange
  · intro i hi
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hi
    exact v.isLt

end Prep

namespace Prep.Machine
open Measured

/-- Non-scalar data carries a bill in the same manner as a register. -/
structure Run (α : Type) where
  out : α
  bill : Bill

/-- A projection of the register bounds for grouping instructions. -/
def Paid (c : Bill) (t w : ℕ) := c.visits ≤ t ∧ c.peak ≤ w+1

variable {a b : Reg} {u v s t w z : ℕ} {c e : Bill}

theorem Paid.join (h : Paid c t w) (k : Paid e s w) : Paid (c.seq e) (t+s) w := by
  exact ⟨Nat.add_le_add h.1 k.1,max_le h.2 k.2⟩

theorem Paid.grow (h : Paid c t w) (ht : t ≤ u) (hw : w ≤ z) : Paid c u z := by
  exact ⟨h.1.trans ht,h.2.trans (Nat.succ_le_succ hw)⟩

theorem paid (h : a.Fits t w) : Paid a.bill t w := by
  exact ⟨h.visits,h.peak⟩

theorem quotient (h : a.Fits t w) (k : b.Fits s w) :
    (op (· / ·) a b).Fits (t+s+1) w := by
  exact h.bin k le_rfl le_rfl ((Nat.size_le_size (Nat.div_le_self _ _)).trans h.size)

/-- Basic binary instructions. -/
def quotientUp (a b : Reg) :=
  op (· / ·) (op (· - ·) (op (· + ·) a b) (readNat 1)) b

theorem upFits (h : a.Fits t w) (k : b.Fits s w) :
    (quotientUp a b).Fits (t+s+s+4) (w+1) := by
  have hu := (h.add k le_rfl).sub (read_fits (le_refl (1:ℕ).size)) (by simp)
  exact (quotient hu (k.mono le_rfl (Nat.le_succ _))).mono (by omega) le_rfl

/-- A zero test costs a further visit. -/
def zero (a : Reg) : Run Bool :=
  ⟨a.val == 0,a.bill.seq (batch 1 (bitLength a.val+1))⟩

theorem zeroPaid (h : a.Fits t w) : Paid (zero a).bill (t+1) w := by
  exact (paid h).join (show Paid (batch 1 (a.val.size+1)) 1 w from
    ⟨le_rfl,Nat.succ_le_succ h.size⟩)

/-- Keep both words of an unreduced fraction. -/
def pair (a b : Reg) : Run RatPair := ⟨⟨a.val,b.val⟩,a.bill.seq b.bill⟩

/-- Test a strict inequality by testing whether the reverse difference is nonzero. -/
def strict (a b : RatPair) : Run Bool :=
  let t := zero (op (· - ·) (op (· * ·) (readNat b.num) (readNat a.den))
    (op (· * ·) (readNat a.num) (readNat b.den)))
  ⟨!t.out,t.bill⟩

@[simp] theorem strict_val (p q : RatPair) : (strict p q).out = below p q := by
  apply Bool.eq_iff_iff.mpr
  simp [strict,zero,below,tsub_eq_zero_iff_le]

theorem strictPaid {p q : RatPair} (hp : Fits p w) (hq : Fits q w) :
    Paid (strict p q).bill 8 (w+w) := by
  exact zeroPaid (((read_fits hq.1).mul (read_fits hp.2)).sub
    ((read_fits hp.1).mul (read_fits hq.2)) le_rfl)

/-- Clear a single field. -/
def clear (d : ℕ) (a : RatPair) : Reg :=
  op (· * ·) (readNat a.num) (op (· / ·) (readNat d) (readNat a.den))

@[simp] theorem clear_val (d : ℕ) (a : RatPair) : (clear d a).val = units d a := by
  rfl

theorem clearFits {d : ℕ} {p : RatPair} (hd : d.size ≤ w) (hp : Fits p w) :
    (clear d p).Fits 5 (w+w) := by
  exact (read_fits hp.1).mul (quotient (read_fits hd) (read_fits hp.2))

/-- A right fold charges the multiplication of every pair of denominators. -/
def product : List Atom → Reg
  | [] => readNat 1
  | a :: r => op (· * ·) (op (· * ·) (readNat a.mark.den) (readNat a.prob.den)) (product r)

@[simp] theorem product_val (r : List Atom) :
    (product r).val = (r.map fun a : Atom ↦ a.mark.den * a.prob.den).prod := by
  induction r <;> simp only [product, read_val, op_val, List.map_cons, List.map_nil,
    List.prod_cons,List.prod_nil, *]

theorem productFits (x : ListedInput) (r : List Atom) (hr : List.Sublist r (atoms x)) :
    (product r).Fits (4*r.length+1) (r.length*(x.bits+x.bits)+1) := by
  induction r with
  | nil => simpa [product] using read_fits (le_refl (1:ℕ).size)
  | cons a r ih =>
    have hb := atomBits x a (hr.subset List.mem_cons_self)
    have hm := read_fits (show a.mark.den.size ≤ x.bits by omega)
    have hp := read_fits (show a.prob.den.size ≤ x.bits by omega)
    have ht := ih ((List.sublist_cons_of_sublist _ (List.Sublist.refl _)).trans hr)
    rw [product,List.length_cons,Nat.succ_mul r.length]
    exact ((hm.mul hp).mul ht).mono (by omega) (by omega)

variable {α β : Type}

/-- Traverse a list, preserving the order and sequencing its bills. -/
def walk (f : α → Run β) : List α → Run (List β)
  | [] => ⟨[],readNat 0 |>.bill⟩
  | a :: l =>
    let u := f a
    let v := walk f l
    ⟨u.out :: v.out,u.bill.seq v.bill⟩

@[simp] theorem walk_val (f : α → Run β) (l : List α) :
    (walk f l).out = l.map (fun a ↦ (f a).out) := by
  induction l <;> simp [walk, *]

theorem walkPaid {f : α → Run β} {l : List α}
    (h : ∀ a ∈ l, Paid (f a).bill t w) : Paid (walk f l).bill (l.length*t+1) w := by
  induction l with
  | nil => simp [walk,Paid,readNat,batch]
  | cons a l ih =>
    have ha := h _ List.mem_cons_self
    specialize ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb))
    rw [walk,List.length_cons,Nat.succ_mul]
    exact (ha.join ih).grow (by omega) le_rfl

/-- Sum integer registers. -/
def total (f : α → Reg) : List α → Reg
  | [] => readNat 0
  | a :: l => op (· + ·) (f a) (total f l)

@[simp] theorem total_val (f : α → Reg) (l : List α) :
    (total f l).val = (l.map (fun a ↦ (f a).val)).sum := by
  induction l <;> simp [total, *]

theorem totalFits {f : α → Reg} {l : List α}
    (h : ∀ a ∈ l, (f a).Fits t w) : (total f l).Fits (l.length*(t+1)+1) (w+l.length) := by
  induction l with
  | nil => simpa [total] using read_fits (show Nat.size 0 ≤ w from Nat.zero_le _)
  | cons a l ih =>
    have ha := h _ List.mem_cons_self
    specialize ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb))
    rw [total,List.length_cons,Nat.succ_mul]
    exact (ha.add ih (Nat.le_add_right _ _)).mono (by omega) (by omega)

/-- Compare by subtraction. Each insertion stops at the first weakly greater value. -/
def put (v : ℕ) : List ℕ → Run (List ℕ)
  | [] => ⟨[v],(readNat v).bill⟩
  | a :: l =>
    let z := zero (op (· - ·) (readNat v) (readNat a))
    if z.out then ⟨v :: a :: l,z.bill⟩ else
      let r := put v l
      ⟨a :: r.out,z.bill.seq r.bill⟩

@[simp] theorem put_val (v : ℕ) (l : List ℕ) :
    (put v l).out = List.orderedInsert (· ≤ ·) v l := by
  induction l with
  | nil => simp [put]
  | cons a l ih =>
    rw [put,List.orderedInsert_cons]
    simp only [zero,op_val,read_val,beq_iff_eq,tsub_eq_zero_iff_le]
    split <;> simp [ih]

theorem putPaid {l : List ℕ} (hv : v.size ≤ w) (hl : ∀ a ∈ l, a.size ≤ w) :
    Paid (put v l).bill (4*l.length+1) w := by
  induction l with
  | nil => simpa [put] using paid (read_fits hv)
  | cons a l ih =>
    have ha := zeroPaid ((read_fits hv).sub (read_fits (hl a List.mem_cons_self)) le_rfl)
    specialize ih (fun b hb ↦ hl b (List.mem_cons_of_mem _ hb))
    rw [put,List.length_cons]
    dsimp only
    split
    · exact ha.grow (by omega) le_rfl
    · exact (ha.join ih).grow (by omega) le_rfl

/-- Insertion sort with measured comparisons. -/
def sort : List ℕ → Run (List ℕ)
  | [] => ⟨[],(readNat 0).bill⟩
  | a :: l =>
    let r := sort l
    let p := put a r.out
    ⟨p.out,r.bill.seq p.bill⟩

@[simp] theorem sort_val (l : List ℕ) :
    (sort l).out = List.insertionSort (· ≤ ·) l := by
  induction l <;> simp [sort, *]

theorem sortPaid {l : List ℕ} (hl : ∀ a ∈ l, a.size ≤ w) :
    Paid (sort l).bill (l.length*(4*l.length+1)+1) w := by
  induction l with
  | nil => simp [sort,Paid,readNat,batch]
  | cons a l ih =>
    have ht (b) (hb : b ∈ l) := hl b (List.mem_cons_of_mem _ hb)
    have hp := putPaid (l := (sort l).out) (hl a List.mem_cons_self)
      (fun b hb ↦ ht b ((List.mem_insertionSort _).mp (by rwa [sort_val] at hb)))
    rw [sort_val,List.length_insertionSort] at hp
    rw [sort,List.length_cons,sort_val]
    exact ((ih ht).join hp).grow (by nlinarith) le_rfl

/-- Clear both fields and integrate a scalar function under one law. -/
def integrateRow (d : ℕ) (r : List Atom) (f : ℕ → Reg) : Reg :=
  total (fun a : Atom ↦
    let m := clear d a.mark
    op (· * ·) (clear d a.prob) ((f m.val).before m.bill)) r

theorem integrateRow_val (d : ℕ) (r : List Atom) (f : ℕ → Reg) (g : ℕ → ℕ)
    (h : ∀ z, (f z).val = g z) : (integrateRow d r f).val = moment d r g := by
  simp only [integrateRow,total_val,op_val,before_val,clear_val,h,moment]

theorem integrateRowFits (x : ListedInput) (i : Fin x.n) (f : ℕ → Reg)
    (hw : x.bits+x.bits ≤ w) (h : ∀ z : ℕ, z.size ≤ x.bits → (f z).Fits t w) :
    (integrateRow (unitDen x) (x.row i) f).Fits (x.bits*(t+12)+1) (w+3*x.bits) := by
  have hd : (unitDen x).size ≤ x.bits := by have := (data x).2; omega
  have hl := x.row_length_le_bits i
  unfold integrateRow
  apply Reg.Fits.mono (i := (x.row i).length * ((5+(5+t)+1)+1)+1)
    (w := (x.bits+x.bits+w)+(x.row i).length)
  · apply totalFits
    intro a ha
    have ht := (mem_atoms x).mpr ⟨i,ha⟩
    have hb := atomBits x a ht
    have hm := clearFits hd (p := a.mark) ⟨by omega,by omega⟩
    have hp := clearFits hd (p := a.prob) ⟨by omega,by omega⟩
    have hf := h (clear (unitDen x) a.mark).val (cleared x a ht).1
    exact hp.mul (hf.seq hm.visits (hm.peak.trans (Nat.succ_le_succ hw)))
  · gcongr ?_ * ?_ + 1
    omega
  · omega

/-- Convert a measured predicate to an integer weight. -/
def bit (p : Run Bool) : Reg := (readNat (if p.out then 1 else 0)).before p.bill

theorem bitFits {p : Run Bool} (h : Paid p.bill t w) (hw : 1 ≤ w) :
    (bit p).Fits (t+1) w := by
  apply Reg.Fits.seq _ h.1 h.2
  apply read_fits
  split <;> simp
  omega

/-- Integer CDF indicator, testing v - t = 0. -/
def atMost (t v : ℕ) := bit (zero (op (· - ·) (readNat v) (readNat t)))

@[simp] theorem atMost_val (t v : ℕ) : (atMost t v).val = if v ≤ t then 1 else 0 := by
  simp [atMost,bit,zero,tsub_eq_zero_iff_le]

/-- One row of individual CDFs. -/
def vector (x : ListedInput) (d t : ℕ) : Run (List ℕ) :=
  walk (fun i ↦
    let k := integrateRow d (x.row i) (atMost t)
    ⟨k.val,k.bill⟩) (List.finRange x.n)

@[simp] theorem vector_val (x : ListedInput) (d t : ℕ) :
    (vector x d t).out = counts x d t := by
  simp only [vector,walk_val,counts,List.ofFn_eq_map]
  exact List.map_congr_left fun i _ ↦ integrateRow_val _ _ _ _ (atMost_val t)

theorem vectorPaid (x : ListedInput) (ht : t.size ≤ x.bits) :
    Paid (vector x (unitDen x) t).bill (x.n*(x.bits*17+1)+1) (5*x.bits+1) := by
  unfold vector
  apply Paid.grow (t := (List.finRange x.n).length*(x.bits*17+1)+1)
    (w := 5*x.bits+1) _ (by simp) le_rfl
  apply walkPaid
  intro i _
  have hh := integrateRowFits x i (atMost t) (w := 2*x.bits+1) (t := 5) (by omega)
    (fun z hz ↦ bitFits (zeroPaid (((read_fits hz).sub (read_fits ht) le_rfl).mono
      le_rfl (by omega))) (by omega))
  exact (paid hh).grow le_rfl (by omega)

/-- Scan the sorted endpoints once, computing the CDF at each left endpoint. -/
def blocks (x : ListedInput) (d : ℕ) : ℕ → List ℕ → Run Grid
  | _, [] => ⟨[],(readNat 0).bill⟩
  | t, a :: l =>
    let row := vector x d t
    let r := blocks x d a l
    ⟨(a,row.out) :: r.out,row.bill.seq r.bill⟩

@[simp] theorem blocks_val (x : ListedInput) (d t : ℕ) (l : List ℕ) :
    (blocks x d t l).out = intervals (counts x d) t l := by
  induction l generalizing t <;> simp [blocks,intervals, *]

theorem blocksPaid (x : ListedInput) {l : List ℕ} (ht : t.size ≤ x.bits)
    (hl : ∀ v ∈ l, v.size ≤ x.bits) :
    Paid (blocks x (unitDen x) t l).bill (l.length*(x.n*(x.bits*17+1)+1)+1) (5*x.bits+1) := by
  induction l generalizing t with
  | nil => simp [blocks,Paid,readNat,batch]
  | cons a l ih =>
    specialize ih (hl _ List.mem_cons_self) (fun v hv ↦ hl v (List.mem_cons_of_mem _ hv))
    rw [blocks,List.length_cons,Nat.succ_mul]
    exact ((vectorPaid x ht).join ih).grow (by omega) le_rfl

/-- Materialize the grid by conversion, insertion sort, and per-label integration. -/
def makeGrid (x : ListedInput) (d : ℕ) : Run Grid :=
  let ys := walk (fun a : Atom ↦
    let v := clear d a.mark
    ⟨v.val,v.bill⟩) (atoms x)
  let zs := sort ys.out
  let g := blocks x d 0 zs.out
  ⟨g.out,(ys.bill.seq zs.bill).seq g.bill⟩

@[simp] theorem makeGrid_val (x : ListedInput) (d : ℕ) : (makeGrid x d).out = grid x d := by
  simp [makeGrid,grid]

theorem makeGridPaid (x : ListedInput) :
    Paid (makeGrid x (unitDen x)).bill
      (x.bits*5+1+(x.bits*(4*x.bits+1)+1)+(x.bits*(x.n*(x.bits*17+1)+1)+1))
      (5*x.bits+1) := by
  let l := (atoms x).map fun a ↦ units (unitDen x) a.mark
  have hd := (data x).2
  have hr := (data x).1
  have hl : l.length ≤ x.bits := by simpa [l] using hr
  have hy (y) (h : y ∈ l) : y.size ≤ x.bits := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact (cleared x a ha).1
  have hz := sortPaid hy
  have hb := blocksPaid x (t := 0) (Nat.zero_le _) (l := l.insertionSort (· ≤ ·))
    (fun v hv ↦ hy v ((List.mem_insertionSort _).mp hv))
  rw [List.length_insertionSort] at hb
  simp only [makeGrid,sort_val,walk_val,clear_val]
  refine Paid.join (Paid.join ?_ (hz.grow (by gcongr) (by omega))) (hb.grow (by gcongr) le_rfl)
  refine Paid.grow (t := (atoms x).length*5+1) (w := x.bits+x.bits) ?_ (by gcongr) (by omega)
  apply walkPaid
  intro a ha
  have hm := atomBits x a ha
  exact paid (clearFits (d := unitDen x) (w := x.bits) (p := a.mark)
    (by omega) ⟨by omega,by omega⟩)

/-- The measured product, grid and scale are sequenced in data-flow order. -/
def initial (x : ListedInput) : Run (ℕ × Fraction) :=
  let d := product (atoms x)
  let g := makeGrid x d.val
  let m := scale d.val d.val x.n g.out
  ⟨(d.val,m),(d.bill.seq g.bill).seq m.bill⟩

@[simp] theorem initial_val (x : ListedInput) :
    (initial x).out = (unitDen x,benchmark x (unitDen x)) := by
  simp only [initial,product_val,makeGrid_val,unitDen,benchmark]

private theorem growth (x : ListedInput) :
    100*span x ≤ span x^2 ∧ 100*span x^2 ≤ span x^3 ∧
    100*span x^3 ≤ span x^4 ∧ 100*span x^4 ≤ span x^5 ∧ 100*span x^5 ≤ span x^6 := by
  have h (k : ℕ) : 100*span x^k ≤ span x^(k+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (room x).1
  exact ⟨by simpa using h 1,h 2,h 3,h 4,h 5⟩

theorem initialPaid (h : x.Valid) :
    Paid (initial x).bill (span x^4) (100*span x^2) := by
  obtain ⟨hb,hl,_,hs,_⟩ := room x
  obtain ⟨h1,h2,h3,_⟩ := growth x
  have hn := x.n_le_bits.trans hl
  have hr := (data x).1.trans hl
  have hm := measured h
  have hd := paid (productFits x _ (List.Sublist.refl _))
  have hg := makeGridPaid x
  have hu : Paid (benchmark x (unitDen x)).bill (x.bits*(5*x.bits+8)+3*x.bits+7)
      (x.bits*x.bits+2*x.bits+1) := ⟨hm.visits,hm.peak⟩
  generalize span x = B at *
  have hd' : (atoms x).length * (x.bits+x.bits) ≤ B * (B+B) :=
    Nat.mul_le_mul hr (Nat.add_le_add hl hl)
  have hw : x.bits*x.bits ≤ B ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hl hl
  simp only [initial,product_val,makeGrid_val]
  refine Paid.grow (Paid.join (Paid.join (hd.grow le_rfl ?_) (hg.grow le_rfl ?_))
    (hu.grow le_rfl ?_)) ?_ (le_refl (100*B^2))
  · rw [mul_add B,← pow_two] at hd'
    omega
  · omega
  · omega
  · apply le_trans (b := 4*B+1 +
      (B*5+1+(B*(4*B+1)+1)+(B*(B*(B*17+1)+1)+1)) +
      (B*(5*B+8)+3*B+7))
    · gcongr
    · ring_nf
      omega

/-! ## Power, price and jump operands -/

/-- Halve the exponent, reusing the square. Fuel only bounds structural
recursion. The zero and parity tests and the quotient are all charged. -/
def fast (a : ℕ) : ℕ → ℕ → Reg
  | 0, _ => readNat 1
  | f+1, e =>
    let done := zero (readNat e)
    if done.out then (readNat 1).before done.bill else
      let k := op (· / ·) (readNat e) (readNat 2)
      let even := zero (op (· - ·) (readNat e) (op (· * ·) (readNat 2) k))
      let r := fast a f k.val
      let y := op (· * ·) (readNat r.val) (readNat r.val)
      let z := op (· * ·) y (readNat (if even.out then 1 else a))
      z.before ((done.bill.seq even.bill).seq r.bill)

theorem fast_val (a f e : ℕ) (he : e ≤ f) : (fast a f e).val = a^e := by
  induction f generalizing e with
  | zero => simp [fast,show e = 0 by omega]
  | succ f ih =>
    simp only [fast,zero,read_val,op_val,beq_iff_eq]
    split
    · next h => simp [h]
    simp only [before_val,op_val,read_val,ih _ (show e / 2 ≤ f by omega), ← pow_add]
    split
    · next h =>
      rw [mul_one,show e/2 + e/2 = e by omega]
    · next h =>
      rw [← pow_succ,show e/2 + e/2 + 1 = e by omega]

theorem fastFits {a f e : ℕ} (ha : a.size ≤ w) (hw : 2 ≤ w) (he : e ≤ f) :
    (fast a f e).Fits (16*e+3) ((e+2)*w+2) := by
  induction f generalizing e with
  | zero =>
    rw [fast]
    exact (read_fits (le_refl (1:ℕ).size)).mono (by omega) (by simp)
  | succ f ih =>
    have h2 := read_fits ((self 2).trans hw)
    have hw' : e+1 ≤ (e+2)*w+2 := by
      have := Nat.le_mul_of_pos_right (e+2) (show 0 < w by omega)
      omega
    have hd := zeroPaid (read_fits (self e))
    rw [fast]
    dsimp only
    split
    · exact ((read_fits (show Nat.size 1 ≤ e+1 by simp)).seq hd.1
        (hd.2.trans (by omega))).mono (by omega) (by omega)
    have hi : e/2 ≤ f := by omega
    have ht := ih hi
    have hn := read_fits ((self e).trans (Nat.le_add_right e w))
    have hk := quotient hn (h2.mono le_rfl (Nat.le_add_left w e))
    have hy := zeroPaid ((hn.mono le_rfl (Nat.le_add_left (e+w) w)).sub (h2.mul hk) le_rfl)
    have hm : (e/2+2)*w+2 ≤ (e+2)*w+2 := by gcongr; omega
    have hs : e+w+w ≤ (e+2)*w+2 := by
      have := Nat.le_mul_of_pos_right e (show 0 < w by omega)
      rw [add_mul]
      omega
    have hc := ((hd.grow le_rfl (by omega : e ≤ (e+2)*w+2)).join (hy.grow le_rfl (by omega))).join
      ((paid ht).grow le_rfl hm)
    have hv := read_fits (show (fast a f (e/2)).val.size ≤ e/2*w+1 by
      rw [fast_val _ _ _ hi]; exact power_size ha _)
    have hr : ∀ b : Bool, (if b then 1 else a).size ≤ w := by
      intro b
      split
      · rw [Nat.size_one]; omega
      · exact ha
    have hu : e/2*w + e/2*w ≤ e*w := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    have he0 : e ≠ 0 := by intro hz; subst e; simp [zero] at *
    rw [show 16*e+3 = (16*e+3-5)+5 by omega]
    apply Reg.Fits.seq (i := 5) (j := 16*e+3-5)
    · apply Reg.Fits.mono ((hv.mul hv).mul (read_fits (hr _))) le_rfl
      rw [add_mul]
      omega
    · exact hc.1.trans (by omega)
    · exact hc.2

/-- Raise a register to a measured exponent. -/
def power (a e : Reg) :=
  (fast a.val e.val e.val).before (a.bill.seq e.bill)

@[simp] theorem power_val (a e : Reg) : (power a e).val = a.val^e.val := by
  exact fast_val _ _ _ le_rfl

theorem powerFits (ha : a.Fits t (span x)) (he : b.Fits s (span x))
    (hn : b.val ≤ 10*span x) :
    (power a b).Fits (t+s+(16*(10*span x)+3)) (12*span x^2) := by
  obtain ⟨hb,_,_,hs,_⟩ := room x
  have hg := (growth x).1
  have ht := fastFits ha.size (by omega) (le_refl b.val)
  have hw : span x ≤ (b.val+2)*span x+2 := by rw [add_mul]; omega
  have hp := ((paid ha).join (paid he)).grow le_rfl hw
  have hh := Nat.mul_le_mul_right (span x) hn
  rw [mul_assoc,← pow_two] at hh
  exact (ht.seq hp.1 hp.2).mono (by omega) (by rw [add_mul]; omega)

/-- Compute η and J once, then read both during the scan. -/
def setup (x : ListedInput) : Run (RatPair × ℕ) :=
  let n := readNat x.acc.num
  let d := op (· * ·) (readNat 100) (readNat x.acc.den)
  let j := quotientUp (op (· * ·) (readNat 4) d) n
  ⟨(⟨n.val,d.val⟩,j.val),(n.bill.seq d.bill).seq j.bill⟩

@[simp] theorem setup_val (x : ListedInput) : (setup x).out = (eta x,depth x) := by
  rfl

theorem setupPaid (x : ListedInput) : Paid (setup x).bill 32 (100*span x^2) := by
  have hb := x.acc_bits_le
  unfold RatPair.bits wordBits at hb
  obtain ⟨hm,hl,_,hs,_⟩ := room x
  have hn := read_fits (show x.acc.num.size ≤ 4+(100+x.bits) by omega)
  have hd := (read_fits (self 100)).mul (read_fits (show x.acc.den.size ≤ x.bits by omega))
  have hj := upFits ((read_fits (self 4)).mul hd) hn
  exact (((paid hn).join ((paid hd).grow le_rfl (by omega))).grow le_rfl
    (Nat.le_succ _)|>.join (paid hj)).grow (by omega) (by omega)

/-- Price and count cap. -/
def priceRun (e : RatPair) (J : ℕ) (m : Fraction) (j : ℕ) : Run RatPair :=
  pair (op (· * ·) (op (· - ·) (readNat J) (readNat j))
    (op (· * ·) (readNat e.num) (readNat m.num)))
    (op (· * ·) (readNat e.den) (readNat m.den))

def capRun (e : RatPair) (j : ℕ) : Run RatPair :=
  let k := op (· * ·) (readNat 10) (readNat j)
  pair (power (readNat e.den) k) (power (readNat e.num) k)

@[simp] theorem priceRun_val (x : ListedInput) (m : Fraction) (j : ℕ) :
    (priceRun (eta x) (depth x) m j).out = quoteAt x m j := by
  rfl

@[simp] theorem capRun_val (x : ListedInput) (j : ℕ) :
    (capRun (eta x) j).out = limit x j := by
  simp only [capRun,pair,power_val,read_val,op_val,limit,List.prod_replicate]

theorem eta_span (x : ListedInput) : Fits (eta x) (span x) := by
  have hm : x.bits + 100 ≤ span x := by unfold span; omega
  exact ⟨(etaFits x).1.trans hm,(etaFits x).2.trans hm⟩

theorem pricePaid (h : x.Valid) {j : ℕ} (hj : j ≤ depth x+1) :
    Paid (priceRun (eta x) (depth x) (benchmark x (unitDen x)) j).bill
      10 (100*span x^2) := by
  obtain ⟨_,_,hj',hs,_⟩ := room x
  have hm := measured h
  have hb := small x
  have hu := (read_fits ((self (depth x)).trans (by omega : depth x ≤ span x))).sub
    (read_fits ((self j).trans (hj.trans hj'))) le_rfl
  have hn := hu.mul ((read_fits (eta_span x).1).mul (read_fits hm.num))
  have hd := (read_fits (eta_span x).2).mul (read_fits hm.den)
  exact ((paid hn).join ((paid hd).grow le_rfl (by omega))).grow le_rfl (by omega)

theorem capPaid (x : ListedInput) {j : ℕ} (hj : j ≤ depth x+1) :
    Paid (capRun (eta x) j).bill (400*span x) (100*span x^2) := by
  obtain ⟨hb,_,hj',hs,_⟩ := room x
  have hj'' : 10+j ≤ span x := by unfold span; omega
  have hk := ((read_fits (self 10)).mul (read_fits (self j))).mono le_rfl hj''
  have hh : (op (· * ·) (readNat 10) (readNat j)).val ≤ 10*span x :=
    Nat.mul_le_mul_left 10 (hj.trans hj')
  have hn := powerFits (read_fits (eta_span x).2) hk hh
  have hd := powerFits (read_fits (eta_span x).1) hk hh
  exact ((paid hn).join (paid hd)).grow (by omega) (by omega)

/-- Sum strict exceedances over the labels. -/
def tailRun (x : ListedInput) (d : ℕ) (q : RatPair) : Run RatPair :=
  pair (total (fun i ↦ integrateRow d (x.row i) (fun v ↦ bit (strict q ⟨v,d⟩)))
    (List.finRange x.n)) (readNat d)

@[simp] theorem tailRun_val (x : ListedInput) (d : ℕ) (q : RatPair) :
    (tailRun x d q).out = tails x d q := by
  have hi (i : Fin x.n) :=
    integrateRow_val d (x.row i) (fun v ↦ bit (strict q ⟨v,d⟩))
      (fun v ↦ if q.num*d < v*q.den then 1 else 0)
      (by intro z; simp [bit,below])
  simp only [tailRun,pair,total_val,hi,tails,List.ofFn_eq_map,read_val]

theorem tailPaid (x : ListedInput) (q : RatPair) (hq : Fits q (span x^2)) :
    Paid (tailRun x (unitDen x) q).bill (span x^3) (100*span x^2) := by
  obtain ⟨hb,hl,_,hs,_⟩ := room x
  obtain ⟨h1,h2,_⟩ := growth x
  have hd : (unitDen x).size ≤ span x^2 := by have := (data x).2; omega
  have ht (i : Fin x.n) := integrateRowFits x i
    (fun v ↦ bit (strict q ⟨v,unitDen x⟩)) (t := 9) (w := span x^2+span x^2) (by omega)
    (fun v hv ↦ bitFits (strictPaid hq ⟨by dsimp; omega,hd⟩) (by omega))
  have hu := totalFits (l := List.finRange x.n) (fun i _ ↦ ht i)
  rw [List.length_finRange] at hu
  have hn := x.n_le_bits.trans hl
  refine Paid.grow (Paid.join ((paid hu).grow le_rfl ?_)
    ((paid (read_fits hd)).grow le_rfl ?_)) ?_ (le_refl (100*span x^2))
  · omega
  · omega
  · apply le_trans (b := span x*(span x*(9+12)+1+1)+1+1)
    · exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul hn
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _) _)) _) _
    ring_nf
    omega

/-- Increment a data index. -/
def advance (j : ℕ) := op (· + ·) (readNat j) (readNat 1)

theorem advanceFits (x : ListedInput) {j : ℕ} (hj : j ≤ depth x) :
    (advance j).Fits 3 (span x+1) := by
  have hb := (room x).1
  have hh := (room x).2.2.1
  exact (read_fits ((self j).trans (by omega : j ≤ span x))).add
    (read_fits (show Nat.size 1 ≤ span x by rw [Nat.size_one]; omega)) le_rfl

/-- A price and its two count tests. The second test is evaluated even if
the first fails, so there is a fixed instruction sequence at each index. -/
def tryAt (x : ListedInput) (d : ℕ) (m : Fraction) (e : RatPair) (J j : ℕ) : Run Bool :=
  let k := advance j
  let q := priceRun e J m j
  let r := priceRun e J m k.val
  let a := capRun e j
  let b := capRun e k.val
  let t := tailRun x d q.out
  let u := tailRun x d r.out
  let lo := strict a.out t.out
  let hi := strict b.out u.out
  let z := zero (readNat q.out.num)
  let c := ((k.bill.seq q.bill).seq r.bill).seq (a.bill.seq b.bill)
  let s := (t.bill.seq u.bill).seq ((lo.bill.seq hi.bill).seq z.bill)
  ⟨!lo.out && (z.out || hi.out),c.seq s⟩

@[simp] theorem tryAt_val (x : ListedInput) (d : ℕ) (m : Fraction) (j : ℕ) :
    (tryAt x d m (eta x) (depth x) j).out = test x d m j := by
  simp only [tryAt,advance,op_val,read_val,priceRun_val,capRun_val,tailRun_val,
    strict_val,zero,test]

theorem tryPaid (h : x.Valid) {j : ℕ} (hj : j ≤ depth x) :
    Paid (tryAt x (unitDen x) (benchmark x (unitDen x)) (eta x) (depth x) j).bill
      (4*span x^3) (100*span x^2) := by
  obtain ⟨hb,_,_,hs,_⟩ := room x
  obtain ⟨h1,h2,_⟩ := growth x
  have hi : j ≤ depth x+1 := by omega
  have hk := Nat.succ_le_succ hj
  let q := quoteAt x (benchmark x (unitDen x))
  have ht (i) (he : i ≤ depth x+1) :
      Paid (strict (limit x i) (tails x (unitDen x) (q i))).bill 8 (100*span x^2) := by
    obtain ⟨hn,hd⟩ := tailsFits x (q i)
    exact (strictPaid (limitFits x i he)
      ⟨hn.trans (by omega),hd.trans (by omega)⟩).grow le_rfl (by omega)
  have hz := zeroPaid (read_fits (quoteFits h j).1)
  have ha := paid (advanceFits x hj)
  have hc := (((ha.grow le_rfl (by omega : span x+1 ≤ 100*span x^2)).join
    (pricePaid h hi)).join (pricePaid h hk)).join ((capPaid x hi).join (capPaid x hk))
  have hd := ((tailPaid x (q j) (quoteFits h j)).join
    (tailPaid x (q (j+1)) (quoteFits h _))).join
    (((ht j hi).join (ht (j+1) hk)).join (hz.grow le_rfl (by omega)))
  simp only [tryAt,advance,op_val,read_val,priceRun_val,capRun_val,tailRun_val]
  exact (hc.join hd).grow (by omega) le_rfl

/-- Stop at the first hit, paying only for the tested indices. -/
def first (f : ℕ → Run Bool) : List ℕ → Reg
  | [] => readNat 0
  | a :: l =>
    let p := f a
    (if p.out then readNat a else first f l).before p.bill

theorem first_val (f : ℕ → Run Bool) (l : List ℕ) :
    (first f l).val = (l.find? (fun a ↦ (f a).out)).getD 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [first,List.find?_cons,before_val]
    cases he : (f a).out <;> simp [ih]

theorem firstFits (f : ℕ → Run Bool) (l : List ℕ)
    (h : ∀ a ∈ l, a.size ≤ w ∧ Paid (f a).bill t w) :
    (first f l).Fits (l.length*t+1) w := by
  induction l with
  | nil => simpa [first] using read_fits (show Nat.size 0 ≤ w from Nat.zero_le _)
  | cons a l ih =>
    obtain ⟨ha,hp⟩ := h a List.mem_cons_self
    specialize ih (fun v hv ↦ h v (List.mem_cons_of_mem _ hv))
    rw [first,List.length_cons,Nat.succ_mul]
    split
    · exact ((read_fits ha).seq hp.1 hp.2).mono (by omega) le_rfl
    · exact (ih.seq hp.1 hp.2).mono (by omega) le_rfl

/-- Skip the scan if the computed scale has zero numerator. -/
def index (x : ListedInput) (d : ℕ) (m : Fraction) (e : RatPair) (J : ℕ) : Reg :=
  let z := zero (readNat m.num)
  if z.out then (readNat 0).before z.bill else
    let k := advance J
    (first (tryAt x d m e J) (List.range k.val)).before (z.bill.seq k.bill)

@[simp] theorem index_val (x : ListedInput) (d : ℕ) (m : Fraction) :
    (index x d m (eta x) (depth x)).val = chooseIndex x d m := by
  simp only [index,chooseIndex,zero,read_val,beq_iff_eq,advance,op_val]
  split
  · rfl
  · simp only [before_val,first_val,tryAt_val,search]

theorem indexPaid (h : x.Valid) :
    Paid (index x (unitDen x) (benchmark x (unitDen x)) (eta x) (depth x)).bill
      (5*span x^4) (100*span x^2) := by
  obtain ⟨hb,_,hj,hs,_⟩ := room x
  have hz := zeroPaid (read_fits (measured h).num)
  have hg := small x
  have hw := hz.grow le_rfl (by omega : _ ≤ 100*span x^2)
  have hf := firstFits (tryAt x (unitDen x) (benchmark x (unitDen x)) (eta x) (depth x))
    (List.range (depth x+1)) (t := 4*span x^3) (w := 100*span x^2) (by
      intro a ha
      have hi := Nat.le_of_lt_succ (List.mem_range.mp ha)
      exact ⟨(self a).trans (by omega),tryPaid h hi⟩)
  rw [List.length_range] at hf
  have hh := hw.join ((paid (advanceFits x (le_refl (depth x)))).grow le_rfl (by omega))
  have hu := Nat.mul_le_mul_right (4*span x^3) hj
  rw [mul_left_comm (span x),← pow_succ'] at hu
  have hh' := (growth x).2.2.1
  have ht := (growth x).2.1
  unfold index
  dsimp only
  split
  · exact (hw.join (paid (read_fits (show Nat.size 0 ≤ 100*span x^2 from
      Nat.zero_le _)))).grow (by omega) le_rfl
  · exact (hh.join (paid hf)).grow (by norm_num at hu; omega) le_rfl

/-! ## Designation and the reserve -/

/-- Measured gain numerator and denominator. -/
def gainRun (r : List Atom) (d : ℕ) (q : RatPair) : Run RatPair :=
  pair (integrateRow d r (fun v ↦ op (· - ·)
    (op (· * ·) (readNat v) (readNat q.den)) (op (· * ·) (readNat q.num) (readNat d))))
    (op (· * ·) (readNat d) (op (· * ·) (readNat d) (readNat q.den)))

@[simp] theorem gainRun_val (r : List Atom) (d : ℕ) (q : RatPair) :
    (gainRun r d q).out = excess r d q := by
  simp only [gainRun,pair,integrateRow,total_val,op_val,before_val,clear_val,read_val,
    excess,moment]

theorem gainPaid (x : ListedInput) (i : Fin x.n) (q : RatPair) (hq : Fits q (span x^2)) :
    Paid (gainRun (x.row i) (unitDen x) q).bill (19*x.bits+6) (100*span x^2) := by
  obtain ⟨_,hl,_,hs,_⟩ := room x
  have hd := read_fits (show (unitDen x).size ≤ span x^2 by have := (data x).2; omega)
  have hm := integrateRowFits x i (fun v ↦ op (· - ·)
      (op (· * ·) (readNat v) (readNat q.den))
      (op (· * ·) (readNat q.num) (readNat (unitDen x))))
    (t := 7) (w := span x^2+span x^2) (by omega) (fun v hv ↦
      ((read_fits (hv.trans (hl.trans hs))).mul (read_fits hq.2)).sub
        ((read_fits hq.1).mul hd) le_rfl)
  have hp := hd.mul (hd.mul (read_fits hq.2))
  exact (((paid hm).grow le_rfl (by omega : _ ≤ 100*span x^2)).join
    ((paid hp).grow le_rfl (by omega))).grow (by omega) le_rfl

/-- Filter a label list, billing the predicate on each entry. -/
def keep (f : α → Run Bool) : List α → Run (List α)
  | [] => ⟨[],(readNat 0).bill⟩
  | a :: l =>
    let t := f a
    let b := keep f l
    ⟨if t.out then a :: b.out else b.out,t.bill.seq b.bill⟩

theorem keep_val (f : α → Run Bool) (l : List α) :
    (keep f l).out = l.filter (fun a ↦ (f a).out) := by
  induction l <;> simp [keep,List.filter_cons, *]

theorem keepPaid {f : α → Run Bool} {l : List α}
    (h : ∀ a ∈ l, Paid (f a).bill t w) : Paid (keep f l).bill (l.length*t+1) w := by
  induction l with
  | nil => simp [keep,Paid,readNat,batch]
  | cons a l ih =>
    have ha := h _ List.mem_cons_self
    specialize ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb))
    rw [keep,List.length_cons,Nat.succ_mul]
    exact (ha.join ih).grow (by omega) le_rfl

def gateRun (e : RatPair) (m : Fraction) : Run RatPair :=
  pair (op (· * ·) (power (readNat e.num) (readNat 5)) (readNat m.num))
    (op (· * ·) (power (readNat e.den) (readNat 5)) (readNat m.den))

@[simp] theorem gateRun_val (x : ListedInput) (m : Fraction) :
    (gateRun (eta x) m).out = gate x m := by
  simp only [gateRun,pair,power_val,read_val,op_val,gate]

theorem gatePaid (h : x.Valid) :
    Paid (gateRun (eta x) (benchmark x (unitDen x))).bill (400*span x) (100*span x^2) := by
  have hb := (room x).1
  have hs := small x
  have hm := measured h
  have he := read_fits ((self 5).trans (by omega : 5 ≤ span x))
  have hh : (readNat 5).val ≤ 10*span x := by rw [read_val]; omega
  have hn := (powerFits (read_fits (eta_span x).1) he hh).mul (read_fits hm.num)
  have hd := (powerFits (read_fits (eta_span x).2) he hh).mul (read_fits hm.den)
  exact ((paid hn).join (paid hd)).grow (by omega) (by omega)

/-- Read each label, compare its gain strictly and write its index if designated. -/
def flagsRun (x : ListedInput) (d : ℕ) (e : RatPair) (m : Fraction) (q : RatPair) :
    Run (List ℕ) :=
  let g := gateRun e m
  let k := keep (fun i ↦
    let r := gainRun (x.row i) d q
    let p := strict g.out r.out
    ⟨p.out,r.bill.seq p.bill⟩) (List.finRange x.n)
  ⟨k.out.map Fin.val,g.bill.seq k.bill⟩

@[simp] theorem flagsRun_val (x : ListedInput) (d : ℕ) (m : Fraction) (q : RatPair) :
    (flagsRun x d (eta x) m q).out = labels x d m q := by
  simp only [flagsRun,keep_val,gateRun_val,gainRun_val,strict_val,labels]

theorem flagsPaid (h : x.Valid) (q : RatPair) (hq : Fits q (span x^2)) :
    Paid (flagsRun x (unitDen x) (eta x) (benchmark x (unitDen x)) q).bill
      (span x^3) (100*span x^2) := by
  obtain ⟨hb,hl,_,hs,_⟩ := room x
  obtain ⟨h1,h2,_⟩ := growth x
  simp only [flagsRun,gateRun_val,gainRun_val]
  refine Paid.grow (Paid.join (gatePaid h)
    (Paid.grow (t := (List.finRange x.n).length * (19*x.bits+6+8)+1)
      (w := 100*span x^2) ?_ le_rfl le_rfl)) ?_ le_rfl
  · apply keepPaid
    intro i _
    obtain ⟨hn,hd⟩ := excessFits x i q hq
    exact (gainPaid x i q hq).join ((strictPaid (gateFits h)
      ⟨hn.trans (by omega),hd.trans (by omega)⟩).grow le_rfl (by omega))
  · rw [List.length_finRange]
    have ht := Nat.mul_le_mul (x.n_le_bits.trans hl)
      (show 19*x.bits+6+8 ≤ 19*span x+6+8 by omega)
    ring_nf at ht ⊢
    omega

/-- Minimum over the strict support set with starting value q. -/
def least (r : RatPair) (q : RatPair) : List Atom → Run RatPair
  | [] => pair (readNat q.num) (readNat q.den)
  | a :: l =>
    let t := least r q l
    let p := strict r a.mark
    let s := strict a.mark t.out
    ⟨if p.out && s.out then a.mark else t.out,(t.bill.seq p.bill).seq s.bill⟩

@[simp] theorem least_val (r q : RatPair) (l : List Atom) :
    (least r q l).out = select r l q := by
  induction l <;> simp [least,pair,select, *]

theorem leastPaid {r q : RatPair} {l : List Atom} (hr : Fits r w) (hq : Fits q w)
    (hl : ∀ a ∈ l, Fits a.mark w) :
    Paid (least r q l).bill (16*l.length+2) (w+w) := by
  induction l with
  | nil =>
    rw [least]
    exact ((paid (read_fits hq.1)).join (paid (read_fits hq.2))).grow (by simp) (by omega)
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    have ht (b) (hb : b ∈ l) := hl b (List.mem_cons_of_mem _ hb)
    have hz : Fits (select r l q) w := by
      rcases select_source r q l with he | ⟨z,hz,he,_⟩
      · rwa [he]
      · rw [he]; exact ht z hz
    simp only [least,List.length_cons,least_val]
    exact (((ih ht).join (strictPaid hr ha)).join (strictPaid ha hz)).grow (by omega) le_rfl

/-- Compute the suffix price, observing the zero branch. -/
def suffixRun (x : ListedInput) (m : Fraction) (e : RatPair) (J j : ℕ) (q : RatPair) :
    Run RatPair :=
  let z := zero (readNat q.num)
  if z.out then ⟨q,z.bill⟩ else
    let k := advance j
    let r := priceRun e J m k.val
    let t := least r.out q (atoms x)
    ⟨t.out,((z.bill.seq k.bill).seq r.bill).seq t.bill⟩

@[simp] theorem suffixRun_val (x : ListedInput) (m : Fraction) (j : ℕ) :
    (suffixRun x m (eta x) (depth x) j (quoteAt x m j)).out = suffix x m j := by
  simp only [suffixRun,suffix,advance,op_val,read_val,priceRun_val,zero,beq_iff_eq]
  split <;> simp

theorem suffixPaid (h : x.Valid) {j : ℕ} (hj : j ≤ depth x) {q : RatPair}
    (hq : Fits q (span x^2)) :
    Paid (suffixRun x (benchmark x (unitDen x)) (eta x) (depth x) j q).bill
      (20*span x) (100*span x^2) := by
  obtain ⟨hb,hl,_,hs,_⟩ := room x
  have hr := (data x).1
  have hz := (zeroPaid (read_fits hq.1)).grow le_rfl (by omega : _ ≤ 100*span x^2)
  have hi := (paid (advanceFits x hj)).grow le_rfl (by omega : _ ≤ 100*span x^2)
  have hm := leastPaid (quoteFits h (j+1)) hq (l := atoms x) (by
    intro a ha
    have := atomBits x a ha
    exact ⟨by omega,by omega⟩)
  simp only [suffixRun,advance,op_val,read_val,priceRun_val]
  split
  · exact hz.grow (by omega) le_rfl
  · exact (((hz.join hi).join (pricePaid h (Nat.succ_le_succ hj))).join
      (hm.grow le_rfl (by omega))).grow (by omega) le_rfl

/-- The reserve ceiling uses integer division. Both numerator and denominator
of the share use computed products, with the cap read from its own pass. -/
def reserveRun (n : ℕ) (e : RatPair) (j : ℕ) (q : RatPair) : Reg :=
  let z := zero (readNat q.num)
  if z.out then (readNat 0).before z.bill else
    let a := capRun e j
    let u := op (· * ·) (op (· * ·) (power (readNat e.num) (readNat 7))
      (readNat a.out.den)) (readNat n)
    let v := op (· * ·) (power (readNat e.den) (readNat 7)) (readNat a.out.num)
    (quotientUp u v).before (z.bill.seq a.bill)

@[simp] theorem reserveRun_val (x : ListedInput) (j : ℕ) (q : RatPair) :
    (reserveRun x.n (eta x) j q).val = reserve x j q := by
  simp only [reserveRun,reserve,zero,read_val,beq_iff_eq,capRun_val]
  split <;> simp only [before_val,read_val,quotientUp,op_val,power_val,up]

theorem reservePaid (x : ListedInput) {j : ℕ} (hj : j ≤ depth x) {q : RatPair}
    (hq : Fits q (span x^2)) :
    Paid (reserveRun x.n (eta x) j q).bill (1000*span x) (100*span x^2) := by
  obtain ⟨hb,hl,_,hs,_⟩ := room x
  have hz := (zeroPaid (read_fits hq.1)).grow le_rfl (by omega : _ ≤ 100*span x^2)
  have hi : j ≤ depth x+1 := by omega
  have he := read_fits ((self 7).trans (by omega : 7 ≤ span x))
  have hh : (readNat 7).val ≤ 10*span x := by rw [read_val]; omega
  have hn := powerFits (read_fits (eta_span x).1) he hh
  have hd := powerFits (read_fits (eta_span x).2) he hh
  obtain ⟨ha,hb'⟩ := limitFits x j hi
  have hu := (hn.mul (read_fits hb')).mul (read_fits ((self _).trans x.n_le_bits))
  have hv := hd.mul (read_fits ha)
  have hc := paid (upFits hu (hv.mono le_rfl (Nat.le_add_right _ _)))
  simp only [reserveRun,capRun_val]
  split
  · exact (hz.join (paid (read_fits (show Nat.size 0 ≤ 100*span x^2 from
      Nat.zero_le _)))).grow (by omega) le_rfl
  · exact ((hz.join (capPaid x hi)).join (hc.grow le_rfl (by omega))).grow
      (by omega) le_rfl

/-! ## Structural instructions

The cost convention is that arithmetic is charged per instrumented operation at actual
operand widths; structural traversal is charged by itemized step counts, audited against
the loops, not derived automatically.

Register expressions are charged as trees. Using a subexpression twice pays its
bill twice. Explicit intermediate results such as the power at the halved exponent in
`fast` are instead read back into fresh registers.

The remaining passes charge the following padded *structural* slots. These
cover traversal, cons tests, copying, integer loop control and tag writes.
They do not replace any arithmetic producing data. Each register magnitude
has at most 100 B² bits and one additional framing bit, where B is `span x`.
Lengths n and r are obtained in the list traversals. The raw bit read and
serialization of the completed table belong to the caller.
-/

/-- Four input passes for length, clearing, sorting input and suffix data.
At most r+1 list slots per insertion, with r insertions. -/
def inputSlots (n r : ℕ) := 4*16*(n+r+1) + 16*(r+1)*(r+1)

/-- One vector of moments. Generate n indices, scan up to n row heads and
r atoms per index, store and traverse the result. Includes the flags pass. -/
def rowSlots (n r : ℕ) := 32*(n+1)*(n+r+1)

/-- r CDF vectors, two tail vectors per candidate, and one flag vector.
Price, branch and pair control use at most 64 structural steps per candidate
and a further 256 for setup, scalar outputs and the suffix. The four powers
per candidate and the final six use at most 10(J+1)+1 recursion levels each. -/
def slots (n r J : ℕ) :=
  inputSlots n r + (r+2*(J+1)+1)*rowSlots n r + 64*(J+1) + 256 +
    (4*(J+1)+6)*16*(10*(J+1)+1)

/-- Actual row lengths, lookup depths, sort length and scan length are bounded
by the dimensions of the traversal blocks. -/
theorem dimensions (x : ListedInput) :
    (∀ i : Fin x.n, i.val < x.n ∧ (x.row i).length ≤ (atoms x).length) ∧
    (grid x (unitDen x)).length = (atoms x).length ∧
    (List.range (depth x+1)).length = depth x+1 := by
  refine ⟨fun i ↦ ⟨i.isLt,(List.sublist_flatten_of_mem (List.get_mem x.rows i)).length_le⟩,
    ?_,List.length_range⟩
  have hl (l : List ℕ) (t : ℕ) :
      (intervals (counts x (unitDen x)) t l).length = l.length := by
    induction l generalizing t <;> simp [intervals, *]
  simp only [grid,hl,List.length_insertionSort,List.length_map]

theorem slots_bound (x : ListedInput) :
    slots x.n (atoms x).length (depth x) ≤ span x^5 := by
  obtain ⟨hb,hl,hj,_,_⟩ := room x
  have hn := x.n_le_bits.trans hl
  have hr := (data x).1.trans hl
  have hd : depth x ≤ span x := by omega
  obtain ⟨h1,h2,h3,h4,_⟩ := growth x
  generalize span x = B at *
  apply le_trans (b := slots B B B)
  · unfold slots inputSlots rowSlots
    gcongr
  unfold slots inputSlots rowSlots
  ring_nf
  omega

end Prep.Machine

open Prep.Machine

/-- The preprocessing program. Each local result contributes both its data and
its bill. Only the structural pass uses a padded block. Input reading and final
serialization are charged by the caller. -/
def measuredRun (x : ListedInput) : Run Fields :=
  let s := initial x
  let d := s.out.1
  let m := s.out.2
  let setupData := setup x
  let e := setupData.out.1
  let J := setupData.out.2
  let i := index x d m e J
  let priceData := priceRun e J m i.val
  let p := priceData.out
  let t := suffixRun x m e J i.val p
  let b := reserveRun x.n e i.val p
  let k := flagsRun x d e m p
  let q := storePair p
  let r := storePair t.out
  let structureBill := batch (slots x.n (atoms x).length J) (100*(x.bits+J+100)^2+1)
  let init := (s.bill.seq setupData.bill).seq i.bill
  let finish := (priceData.bill.seq t.bill).seq (b.bill.seq k.bill)
  let writes := q.bill.seq r.bill
  ⟨⟨d,m,i.val,q,r,b.val,k.out⟩,((init.seq finish).seq writes).seq structureBill⟩

/-- Compute the maximum, scan the fallbacks and construct the designated list. -/
def prepare (x : ListedInput) : Prepared :=
  let r := measuredRun x
  ⟨r.out,r.bill⟩

/-- Data and charge are projections of one measured execution. -/
theorem prepare_run (x : ListedInput) :
    prepare x = ⟨(measuredRun x).out,(measuredRun x).bill⟩ := by
  rfl

/-- Integer arithmetic implements the specification field for field. -/
theorem measuredRun_eq (x : ListedInput) : (measuredRun x).out = plan x := by
  simp only [measuredRun,initial_val,setup_val,index_val,priceRun_val,suffixRun_val,
    reserveRun_val,flagsRun_val,plan]

theorem prepare_fields (x : ListedInput) : (prepare x).toFields = plan x := by
  exact measuredRun_eq x

/-- Both kinds of input denominators divide the single computed denominator. -/
theorem prepare_d (h : x.Valid) :
    0 < (prepare x).d ∧ ∀ i a, a ∈ x.row i →
      a.mark.den ∣ (prepare x).d ∧ a.prob.den ∣ (prepare x).d := by
  simp only [prepare_fields]
  exact plan_d h

/-- Exact maximum, including the zero instance. -/
theorem prepare_scale (h : x.Valid) : (prepare x).m.real = prophet (x.I h) := by
  simp only [prepare_fields]
  exact plan_scale h

/-- Every returned fraction has a positive denominator. -/
theorem prepare_pos (h : x.Valid) :
    0 < (prepare x).m.den ∧ 0 < (prepare x).q.den ∧ 0 < (prepare x).t.den := by
  simp only [prepare_fields]
  exact plan_pos h

/-- The computed fallback and flags satisfy the finite policy hypotheses. -/
theorem prepare_spec (h : x.Valid) (hm : 0 < prophet (x.I h)) :
    let z := prepare x
    let η := x.eps/100
    Success (x.I h) η z.j ∧ z.q.real = price η (prophet (x.I h)) z.j ∧
      z.t.real = cutoff (x.I h) η z.q.real ∧ z.b = reserveSize x.n η (cap η z.j) z.q.real ∧
      z.flags.Nodup ∧ z.flags.toFinset = (designated (x.I h) η z.q.real).image Fin.val := by
  simp only [prepare_fields]
  exact plan_spec h hm

/-- Quadratic field widths, with a linear bound for the common denominator. -/
theorem prepare_width (h : x.Valid) :
    let z := prepare x
    let v := (x.bits + levels (x.eps/100) + 100)^2
    z.d.size ≤ x.bits ∧ z.m.num.size ≤ v ∧ z.m.den.size ≤ v ∧
      z.q.num.size ≤ v ∧ z.q.den.size ≤ v ∧ z.t.num.size ≤ v ∧ z.t.den.size ≤ v := by
  simp only [prepare_fields]
  exact plan_width h

namespace Prep

/-- Polynomial visit and peak bounds on the executed instructions. -/
theorem bill_bounds (h : x.Valid) :
    (prepare x).bill.visits ≤ span x^6 ∧ (prepare x).bill.peak ≤ span x^4 := by
  let d := unitDen x
  let m := benchmark x d
  let j := chooseIndex x d m
  have hj : j ≤ depth x := index_le x d m
  have hq := quoteFits h j
  have ht := suffixFits h j
  have write {q : RatPair} (hw : Fits q (span x^2)) :
      Paid (storePair q).bill 2 (100*span x^2) :=
    ⟨le_rfl,Nat.succ_le_succ ((max_le hw.1 hw.2).trans (by omega))⟩
  have hc : Paid (batch (slots x.n (atoms x).length (depth x)) (100*span x^2+1))
      (span x^5) (100*span x^2) := ⟨slots_bound x,le_rfl⟩
  have hi := ((initialPaid h).join (setupPaid x)).join (indexPaid h)
  have hf := ((pricePaid h (Nat.le_succ_of_le hj)).join (suffixPaid h hj hq)).join
    ((reservePaid x hj hq).join (flagsPaid h _ hq))
  have hb := (((hi.join hf).join ((write hq).join (write ht))).join hc)
  obtain ⟨hl,_,_,hs,hw⟩ := room x
  obtain ⟨h1,h2,h3,h4,h5⟩ := growth x
  simp only [prepare,measuredRun,initial_val,setup_val,index_val,priceRun_val,suffixRun_val]
  exact ⟨hb.1.trans (by omega),hb.2.trans hw⟩

end Prep

/-- End-to-end charge and field bounds for preprocessing. The exponent is
absolute. The input read and table and output steps are separate. -/
theorem prepare_cost (h : x.Valid) :
    let z := prepare x
    let u := (x.bits + levels (x.eps/100) + 100)^30
    z.bill.charge ≤ u ∧ z.d.size ≤ u ∧ z.m.num.size ≤ u ∧ z.m.den.size ≤ u ∧
      z.q.num.size ≤ u ∧ z.q.den.size ≤ u ∧ z.t.num.size ≤ u ∧ z.t.den.size ≤ u ∧
      z.j ≤ u ∧ z.b.size ≤ u ∧ z.flags.length ≤ x.n ∧ ∀ i ∈ z.flags, i < x.n := by
  have hf := plan_width h
  simp only [prepare_fields]
  rw [← depth_eq h] at hf ⊢
  obtain ⟨hd,hm,hm',hq,hq',ht,ht'⟩ := hf
  obtain ⟨hb,hl,hj,hs,hw⟩ := room x
  have hp : 1 ≤ span x := by omega
  have hu : span x^2 ≤ span x^30 := Nat.pow_le_pow_right hp (by decide)
  have hv : width x ≤ span x^30 := Nat.pow_le_pow_right hp (by decide : 4 ≤ 30)
  have hc : (prepare x).bill.charge ≤ span x^30 := by
    obtain ⟨hn,hr⟩ := bill_bounds h
    calc
      _ ≤ span x^6 * (span x^4)^2 :=
        (prepare x).bill.priced.trans (Nat.mul_le_mul hn (Nat.pow_le_pow_left hr 2))
      _ = span x^(6+4*2) := by rw [pow_add,pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right hp (by decide)
  have hi : (plan x).j ≤ depth x := index_le x (plan x).d (plan x).m
  let p := quoteAt x (plan x).m (plan x).j
  have hr : (plan x).b.size ≤ 24*span x^2 := (pass_widths h).reserve _ hi p
  exact ⟨hc,hd.trans (hl.trans (hs.trans hu)),hm.trans hu,hm'.trans hu,hq.trans hu,
    hq'.trans hu,ht.trans hu,ht'.trans hu,hi.trans (by omega : depth x ≤ span x^30),
    hr.trans (by omega : 24*span x^2 ≤ span x^30),
    label_bounds x (plan x).d (plan x).m p⟩

end ProphetSeparation.EPTAS

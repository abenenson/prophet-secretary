module

public import ProphetSeparation.Online.Direct.Plan
public import ProphetSeparation.Online.Result
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A controller with one additive residue per phase

The register for a phase encodes the remaining designated subset. On
a fitting set the decoder is exact. Each threshold uses the child key,
after subtracting the arrival, and excludes that identity from sampling.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Online.Direct

open Finset Phase WidthBarrier
open scoped BigOperators

variable {n : ℕ}

/-- A table maps the remaining set to the part decoded for the current phase. -/
abbrev Reader (n : ℕ) := Finset (Fin n) → Finset (Fin n)

namespace Plan
variable (P : Plan n)

/-- The full-information lookup uses the exact designated intersection. -/
def exactSet (R : Finset (Fin n)) := R ∩ P.labels (P.owner R.card)

/-- Guaranteed behavior of a reader when the relevant phase register fits. -/
def Accurate (read : Reader n) :=
  ∀ R, (P.exactSet R).card ≤ capacity P.η → read R = P.exactSet R

private theorem identify {α : Type} [DecidableEq α] {S T : Finset α}
    (h : Sparse.counts id S = Sparse.counts id T) : S = T := by
  ext i
  have h' := congrFun h i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    simp [Sparse.counts, filter_eq', hs, ht] at *

private theorem residue (D : Finset (Fin n)) (hd : D.card ≤ names P.η) :
    ∃ r : Phase.Record (Fin n) (width P.η), ∀ S T, r.key S = r.key T →
      (S ∩ D).card ≤ capacity P.η → (T ∩ D).card ≤ capacity P.η → S ∩ D = T ∩ D := by
  obtain ⟨p, hp, hu, w, hw⟩ := Sparse.code (capacity P.η) (id : ↥D → ↥D)
  let : NeZero p := ⟨hp.ne'⟩
  let sub (S : Finset (Fin n)) := S.subtype (· ∈ D)
  let f (S : Finset (Fin n)) := ∑ i ∈ sub S, w i
  have hstep : ∀ {S T : Finset (Fin n)} {i}, i ∈ S → i ∈ T → f S = f T →
      f (S.erase i) = f (T.erase i) := by
    intro S T i hi hj he
    by_cases h : i ∈ D
    · let j : ↥D := ⟨i, h⟩
      have her (U : Finset (Fin n)) : sub (U.erase i) = (sub U).erase j := by
        ext k
        simp [sub, j, Subtype.ext_iff]
      unfold f at *
      rw [her, her, sum_erase_eq_sub (show j ∈ sub S from mem_subtype.mpr hi),
        sum_erase_eq_sub (show j ∈ sub T from mem_subtype.mpr hj), he]
    · have her (U : Finset (Fin n)) : sub (U.erase i) = sub U := by
        ext k
        have hn : k.val ≠ i := by rintro rfl; exact h k.property
        simp [sub, hn]
      unfold f at *
      rwa [her, her]
  have hsize : Fintype.card (ZMod p) ≤ 2 ^ width P.η := by
    rw [ZMod.card]
    refine hu.trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [Fintype.card_coe]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.clog_mono_right _ (Nat.add_le_add_right hd _))) _
  obtain ⟨r, hr⟩ := Phase.Record.pack f hstep hsize
  refine ⟨r, fun S T he hs ht ↦ ?_⟩
  have hc (U : Finset (Fin n)) : (sub U).card = (U ∩ D).card := by
    rw [show sub U = U.subtype (· ∈ D) by rfl, card_subtype]
    congr 1
  have hh : sub S = sub T := identify (hw _ _ ((hc S).le.trans hs) ((hc T).le.trans ht)
    (hr he))
  ext i
  by_cases hi : i ∈ D
  · have := Finset.ext_iff.mp hh ⟨i, hi⟩
    simpa [sub, hi] using this
  · simp [hi]

/-- Normalized threshold for a decision with child set R. -/
def threshold (read : Reader n) (R : Finset (Fin n)) (i : Fin n) :=
  lookup (univ.erase i) (P.labels (P.owner R.card)) P.game.V R.card (read R)

/-- The suffix takes ties. Ordinary decisions use strict comparison. -/
def take (read : Reader n) (R : Finset (Fin n)) (i : Fin n) (v : ℝ) :=
  if R.card < P.b then decide (P.price P.b ≤ v / P.m.o)
  else decide (P.threshold read R i < v / P.m.o)

/-- Policy on the observed history. All memory use is through the reader. -/
def policy (read : Reader n) : Policy n :=
  fun h i ↦ P.take read ((remaining h).erase i) i

theorem legal (read : Reader n) : General.Admissible (P.policy read) := by
  intro X _ l _ i v hv
  rcases isEmpty_or_nonempty X with h|h
  · simp [Set.eq_empty_of_isEmpty]
  let x := Classical.choice h
  have he (y : X) : remaining (General.observe l y) = remaining (General.observe l x) :=
    General.remaining_observe l y x
  simp only [policy, he, take]
  split <;> simp only [decide_eq_true_eq]
  · exact measurableSet_le measurable_const (hv.div_const _)
  · exact measurableSet_lt measurable_const (hv.div_const _)

private theorem decoder {D : Finset (Fin n)} {u K : ℕ} (r : Phase.Record (Fin n) u)
    (h : ∀ S T, r.key S = r.key T → (S ∩ D).card ≤ K → (T ∩ D).card ≤ K →
      S ∩ D = T ∩ D) :
    ∃ f : Fin (2^u) → Finset (Fin n), ∀ S, (S ∩ D).card ≤ K → f (r.key S) = S ∩ D := by
  classical
  let ok (k : Fin (2^u)) (S : Finset (Fin n)) := r.key S = k ∧ (S ∩ D).card ≤ K
  refine ⟨fun k ↦ if he : ∃ T, ok k T then he.choose ∩ D else ∅, fun S hs ↦ ?_⟩
  have he : ∃ T, ok (r.key S) T := ⟨S, rfl, hs⟩
  simp only [dite_eq_left he]
  exact h he.choose S he.choose_spec.1 he.choose_spec.2 hs

/-- The reader uses the entire joined record only to select the current residue. -/
theorem controller :
    ∃ read : Reader n, P.Accurate read ∧
      ∃ C : Controller n 0 (2 ^ (phases P.η * width P.η)), C.dateFree ∧
        C.reward (General.embed P.m.I) none = reward P.m.I (P.policy read) := by
  classical
  choose r hr using fun e : ↥P.ends ↦ P.residue (P.labels e) (P.alphabet e.property)
  have hsize : (∑ _ : ↥P.ends, width P.η) ≤ phases P.η * width P.η := by
    simpa using Nat.mul_le_mul_right (width P.η) P.count
  obtain ⟨R, hR⟩ := Phase.Record.join r hsize
  choose decode hd using fun e ↦ decoder (r e) (hr e)
  let idx (s) : ↥P.ends := ⟨P.owner s, P.member s⟩
  let read : Reader n := fun S ↦ decode (idx S.card) ((r (idx S.card)).key S)
  refine ⟨read, ?_, ?_⟩
  · intro S hs
    have hu := hd (idx S.card) S
    simp only [read, idx, exactSet] at hu hs ⊢
    exact hu hs
  · rw [← Six.reward_embed]
    apply coded_policy _ (P.legal read) R.key
    intro h g i _ hc hi hj he
    have hd := R.step hi hj he
    have hs : ((remaining h).erase i).card = ((remaining g).erase i).card := by
      rw [card_erase_of_mem hi, card_erase_of_mem hj, hc]
    have hr' : read ((remaining h).erase i) = read ((remaining g).erase i) := by
      unfold read
      rw [hs, hR hd]
    exact ⟨by funext v; simp only [policy, take, threshold, hr', hs]; rfl, hd⟩

variable (read : Reader n)

/-- Expected payment for a fixed arriving identity, in online units. -/
def edge (R : Finset (Fin n)) (i : Fin n) (y : ℝ) :=
  (P.m.I i).mean fun v ↦ if P.take read R i v then v / P.m.o else y

/-- Backward evaluation of the threshold table. -/
def eval : ℕ → Finset (Fin n) → ℝ
  | 0, _ => 0
  | k+1, S => 𝔼 i ∈ S, P.edge read (S.erase i) i (eval k (S.erase i))

/-- Normalized payoff starting at a given set of remaining labels. -/
def earned (S : Finset (Fin n)) := P.eval read S.card S

theorem earned_eq {S : Finset (Fin n)} (hs : S.Nonempty) :
    P.earned read S = 𝔼 i ∈ S, P.edge read (S.erase i) i (P.earned read (S.erase i)) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs.card_pos.ne'
  unfold earned
  rw [hk, eval]
  exact expect_congr rfl fun i hi ↦ by rw [card_erase_of_mem hi, hk, Nat.succ_sub_one]

theorem earned_full :
    P.earned read univ = reward P.m.I (P.policy read) / P.m.o := by
  suffices ∀ k S h, remaining h = S →
      P.eval read k S = play P.m.I (P.policy read) k S h / P.m.o by
    rw [earned, card_univ, Fintype.card_fin]
    exact this n univ [] rfl
  intro k
  induction k with
  | zero => simp [eval, play]
  | succ k ih =>
    intro S h he
    rw [eval, play, nextMean, expect_eq_sum_div_card, div_right_comm]
    conv_rhs => lhs; rw [sum_div]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [edge, Law.mean, Law.mean, sum_div]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [mul_div_assoc, policy, he]
    split
    · rfl
    · rw [ih _ ((i,v)::h) (by rw [remaining, he])]

theorem earned_nn (S : Finset (Fin n)) : 0 ≤ P.earned read S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simp [earned, eval]
    rw [P.earned_eq _ hs]
    refine expect_nonneg fun i hi ↦ sum_nonneg fun v hv ↦
      mul_nonneg ((P.m.I i).mass_nonneg v hv) ?_
    dsimp
    split
    · exact div_nonneg ((P.m.I i).value_nonneg v hv) P.m.pos.le
    exact ih _ (erase_ssubset hi)

theorem step_eq (i : Fin n) (x : ℝ) :
    P.m.step i x = (P.m.I i).mean (fun v ↦ max (v / P.m.o) x) := by
  rw [P.m.step_eq, T, Law.mean, Law.mean, sum_div]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [mul_div_assoc, ← max_div_div_right P.m.pos.le, mul_div_cancel_right₀ _ P.m.pos.ne']

theorem earned_le (S : Finset (Fin n)) : P.earned read S ≤ P.m.V S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simpa [earned, eval] using (P.m.val_mem ∅).1
    rw [P.earned_eq _ hs, ← P.m.bell_eq]
    refine expect_le_expect fun i hi ↦ ?_
    rw [Phase.Market.update, P.step_eq]
    refine sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left ?_ ((P.m.I i).mass_nonneg v hv)
    dsimp
    split
    · exact le_max_left ..
    exact (ih _ (erase_ssubset hi)).trans (le_max_right ..)

theorem edge_le {R : Finset (Fin n)} {i : Fin n} {x y c : ℝ} (hc : 0 ≤ c)
    (h : x ≤ y + c) : P.edge read R i x ≤ P.edge read R i y + c := by
  rw [edge, edge, ← mean_const_add]
  refine sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left ?_ ((P.m.I i).mass_nonneg v hv)
  dsimp
  split
  · exact le_add_of_nonneg_right hc
  · exact h

theorem suffix {S : Finset (Fin n)} (hs : S.card ≤ P.b) :
    P.price P.b * (1 - P.m.miss (P.price P.b) S) ≤ P.earned read S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · simp [Phase.Market.miss, earned, eval]
    rw [P.earned_eq read hn, ← expect_const hn (P.price P.b * _)]
    refine expect_le_expect fun i hi ↦ ?_
    have hc : (S.erase i).card < P.b := by have := card_erase_add_one hi; omega
    rw [Phase.Market.miss, ← mul_prod_erase _ _ hi]
    let z := P.price P.b
    let a := P.m.miss z (S.erase i)
    have he : z * (1 - (1 - P.m.prob z i)*a) =
        (P.m.I i).mean fun v ↦ if z ≤ v / P.m.o then z else z * (1-a) := by
      have ht := weak_pay (P.m.I i) (z*P.m.o) a
      apply mul_right_cancel₀ P.m.pos.ne'
      rw [mul_right_comm, Phase.Market.prob, ht, Law.mean, Law.mean, sum_mul]
      refine sum_congr rfl fun v _ ↦ ?_
      simp only [le_div_iff₀ (show 0 < P.m.o from P.m.pos), Phase.Market.o]
      split <;> ring
    change z * (1 - (1 - P.m.prob z i)*a) ≤ _
    rw [he, edge]
    refine sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left ?_ ((P.m.I i).mass_nonneg v hv)
    simp only [take, ite_eq_left hc, decide_eq_true_eq, z]
    split
    · assumption
    · exact ih _ (erase_ssubset hi) hc.le

end Plan
end ProphetSeparation.Online.Direct

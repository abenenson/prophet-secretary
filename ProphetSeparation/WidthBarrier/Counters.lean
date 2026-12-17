module

public import ProphetSeparation.WidthBarrier.Bridge
public import ProphetSeparation.Flags.Transfer
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.FinRange

/-!
# Implementing positional tables with restricted memory

`flag_inclusion` realizes a positional flag rule in the larger class allowing dates.
A rule whose tests depend only on remaining multiplicities can use counters.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WidthBarrier
open MeasureTheory Finset
variable {n k S d : ℕ}

private def seen (z : Record n) : Finset (Fin n) :=
  univ.filter fun i ↦ (z i).1

private def forget (l : List (Timed n)) : History n :=
  l.map fun p ↦ (p.1, p.2.2)


private lemma seen_record (K : Finset (Fin n)) (l : List (Timed n)) :
    seen (record K l) = K \ remaining (forget l) := by
  induction l with
  | nil => ext; simp [seen, record, forget, remaining]
  | cons p l ih =>
    obtain ⟨i,t,v⟩ := p
    ext j
    have hj := Finset.ext_iff.mp ih j
    simp only [seen, mem_filter, mem_univ, true_and, mem_sdiff, forget] at hj ⊢
    simp only [record, List.map_cons, remaining, mem_erase]
    split <;> grind

private lemma seen_meas (F : Finset (Fin n)) : MeasurableSet {z : Record n | seen z = F} := by
  simp only [Finset.ext_iff, Set.ofPred_forall, seen, mem_filter, mem_univ, true_and]
  apply MeasurableSet.iInter
  intro i
  have hm : MeasurableSet {z : Record n | (z i).1 = true} :=
    (measurable_fst.comp (measurable_pi_apply i)) (measurableSet_singleton true)
  by_cases h : i ∈ F
  · simpa [h] using hm
  simp only [h, iff_false]
  exact hm.compl

private lemma current_meas {π : Policy n} (hp : General.Admissible π) (h : History n)
    (i : Fin n) : MeasurableSet {v | π h i v = true} := by
  let H := h.map fun p ↦ (p.1, fun _ : ℝ ↦ p.2)
  have hm : ∀ p ∈ H, Measurable p.2 := by
    intro p hp
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    exact measurable_const
  simpa [General.observe, H, Function.comp_def] using hp H hm i id measurable_id

-- Choose one public representative history for every observable combination.
-- Its existence and the correctness of its use are needed only on reachable inputs.
private def consistent (K : Finset (Fin n)) (code : Finset (Fin n) → Fin S) (r : ℕ)
    (y : Fin S) (F : Finset (Fin n)) (i : Fin n) (h : History n) : Prop :=
  h.length = r ∧ (remaining h).card + r = n ∧ i ∈ remaining h ∧
    code (remaining h) = y ∧ K \ remaining h = F

private def rep (K : Finset (Fin n)) (code : Finset (Fin n) → Fin S) (r : ℕ)
    (y : Fin S) (F : Finset (Fin n)) (i : Fin n) :=
  Classical.epsilon (consistent K code r y F i)

private def table (π : Policy n) (hp : General.Admissible π) (K : Finset (Fin n))
    (hk : K.card ≤ k) (code : Finset (Fin n) → Fin S) : Controller n k S where
  K := K
  budget := hk
  init := code univ
  step r y z i _ v :=
    let h := rep K code r y (seen z) i
    if π h i v then none else some (code ((remaining h).erase i))
  borel := by
    intro r y i a
    let f (F : Finset (Fin n)) (v : ℝ) :=
      let h := rep K code r y F i
      if π h i v then none else some (code ((remaining h).erase i))
    have hm (F) : MeasurableSet {v | f F v = a} := by
      have h := current_meas hp (rep K code r y F i) i
      have he : {v | f F v = a} =
          ({v | π (rep K code r y F i) i v = true} ∩ { _v : ℝ | none = a}) ∪
          ({v | π (rep K code r y F i) i v = true}ᶜ ∩
            { _v : ℝ | some (code ((remaining (rep K code r y F i)).erase i)) = a}) := by
        ext v
        simp only [f, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
        split <;> grind
      rw [he]
      exact (h.inter (by simp)).union (h.compl.inter (by simp))
    change MeasurableSet {z : Record n × ℝ × ℝ | f (seen z.1) z.2.2 = a}
    have he : {z : Record n × ℝ × ℝ | f (seen z.1) z.2.2 = a} =
        ⋃ F, {z | seen z.1 = F} ∩ {z | f F z.2.2 = a} := by ext; simp
    rw [he]
    exact MeasurableSet.iUnion fun F ↦ (measurable_fst (seen_meas F)).inter
      ((measurable_snd.comp measurable_snd) (hm F))

private lemma table_dateFree {π : Policy n} {hp : General.Admissible π}
    {K : Finset (Fin n)} {hk : K.card ≤ k} {code : Finset (Fin n) → Fin S} :
    (table π hp K hk code).dateFree := by
  intro r y a b i t u v h
  have hs : seen a = seen b := by
    ext j
    simp only [seen, mem_filter, (h j).1]
  simp only [table, hs]

private def sufficient (π : Policy n) (K : Finset (Fin n)) (code : Finset (Fin n) → Fin S) :=
  ∀ (h g : History n) (i : Fin n), h.length = g.length →
    (remaining h).card = (remaining g).card → i ∈ remaining h → i ∈ remaining g →
    code (remaining h) = code (remaining g) → K \ remaining h = K \ remaining g →
    π h i = π g i ∧ code ((remaining h).erase i) = code ((remaining g).erase i)

private lemma simulate {π : Policy n} (hp : General.Admissible π) (K : Finset (Fin n))
    (hk : K.card ≤ k) (code : Finset (Fin n) → Fin S) (hs : sufficient π K code)
    (t x : Draw n) (h : List (Timed n)) (l : List (Fin n))
    (hl : l.Nodup) (ha : ∀ i ∈ l, i ∈ remaining (forget h))
    (hr : (remaining (forget h)).card + h.length = n)
    (hy : (table π hp K hk code).state none h = some (code (remaining (forget h)))) :
    playTimed ((table π hp K hk code).policy none) t x h l =
      playTimed (liftPolicy π) t x h l := by
  induction l generalizing h with
  | nil => rfl
  | cons i l ih =>
    let A := remaining (forget h)
    have hi := ha i List.mem_cons_self
    let g := rep K code h.length (code A) (K \ A) i
    have hg : consistent K code h.length (code A) (K \ A) i g :=
      Classical.epsilon_spec ⟨forget h, by simp [forget], hr, hi, rfl, rfl⟩
    obtain ⟨hg₁,hg₂,hg₃,hg₄,hg₅⟩ := hg
    have hcard : (remaining g).card = A.card := Nat.add_right_cancel (hg₂.trans hr.symm)
    obtain ⟨ht, hu⟩ := hs g (forget h) i (by simp [hg₁, forget]) hcard hg₃ hi hg₄ hg₅
    have he : (table π hp K hk code).state none ((i,t i,x i) :: h) =
        if π (forget h) i (x i) then none else some (code (A.erase i)) := by
      rw [Controller.state, hy, Option.bind_some]
      have hk' : visible (table π hp K hk code) none = K := by simp [visible, table]
      rw [hk']
      simp only [table, seen_record]
      change (if π g i (x i) then none else some (code ((remaining g).erase i))) = _
      rw [ht, hu]
    rw [playTimed, playTimed, Controller.policy, he]
    change (if _ then _ else _) = if π (forget h) i (x i) then _ else _
    cases hb : π (forget h) i (x i) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.isNone_some]
      refine ih _ (List.nodup_cons.mp hl).2 ?_ ?_ (by rw [hb] at he; exact he)
      · intro j hj
        change j ∈ A.erase i
        exact mem_erase.mpr ⟨fun e ↦ (List.nodup_cons.mp hl).1 (e ▸ hj),
          ha j (List.mem_cons_of_mem _ hj)⟩
      · change (A.erase i).card + (h.length + 1) = n
        rw [card_erase_of_mem (show i ∈ A from hi)]
        have hpos : 0 < A.card := card_pos.mpr ⟨i,hi⟩
        change A.card + h.length = n at hr
        omega

private lemma table_reward (I : General.Instance n) {π : Policy n} (hp : General.Admissible π)
    (K : Finset (Fin n)) (hk : K.card ≤ k) (code : Finset (Fin n) → Fin S)
    (hs : sufficient π K code) :
    (table π hp K hk code).reward I none = General.reward I π := by
  rw [← timedReward_liftPolicy I π hp]
  apply integral_congr_ae
  refine ae_of_all _ fun z ↦ simulate hp K hk code hs z.1 z.2 [] _
    (List.nodup_ofFn.mpr (Tuple.sort z.1).injective) (by simp [forget, remaining])
    (by simp [forget, remaining]) rfl

/-- A code for the remaining identities suffices when the current decision
and the next code depend only on rank, current identity and current code. The
remaining cardinality at a valid history is known from the rank. -/
theorem coded_policy (I : General.Instance n) {π : Policy n} (hp : General.Admissible π)
    (code : Finset (Fin n) → Fin S)
    (hs : ∀ (h g : History n) (i : Fin n), h.length = g.length →
      (remaining h).card = (remaining g).card → i ∈ remaining h → i ∈ remaining g →
      code (remaining h) = code (remaining g) →
      π h i = π g i ∧ code ((remaining h).erase i) = code ((remaining g).erase i)) :
    ∃ C : Controller n 0 S, C.dateFree ∧ C.reward I none = General.reward I π := by
  exact ⟨table _ hp ∅ (by simp) code, table_dateFree, table_reward I hp _ _ _
    (fun h g i hl hc hi hj he _ ↦ hs h g i hl hc hi hj he)⟩

/-- A positional flag table is realized by a date-free controller using
only the designated presence flags. -/
theorem flag_inclusion (I : General.Instance n) (r : ProphetSeparation.Flags.Rule n k)
    (hp : General.Admissible r.policy) :
    ∃ C : Controller n k 1, C.dateFree ∧ C.flagsOnly ∧
      C.reward I none = General.reward I r.policy := by
  refine ⟨table _ hp r.K r.budget (fun _ ↦ 0), table_dateFree, ?_, table_reward I hp _ _ _ ?_⟩
  · intro j y i t v a b he
    have h : seen a = seen b := by simp [seen, he]
    simp only [table, h]
  intro h g i hl _ _ _ _ he
  exact ⟨by simp [ProphetSeparation.Flags.Rule.policy, hl, he], rfl⟩

/-- Remaining multiplicities by law class. -/
def counts (c : Fin n → Fin d) (A : Finset (Fin n)) (j : Fin d) : ℕ :=
  #(A.filter fun i ↦ c i = j)

variable {c : Fin n → Fin d} {A B : Finset (Fin n)}

private lemma count_card (h : counts c A = counts c B) : A.card = B.card := by
  have he (s : Finset (Fin n)) : s.card = ∑ j, counts c s j :=
    card_eq_sum_card_fiberwise (f := c) fun _ _ ↦ mem_univ _
  rw [he A, he B, h]

private lemma count_erase (h : counts c A = counts c B) {i j : Fin n}
    (hi : i ∈ A) (hj : j ∈ B) (hc : c i = c j) :
    counts c (A.erase i) = counts c (B.erase j) := by
  funext a
  have he := congrFun h a
  unfold counts at *
  rw [filter_erase, filter_erase]
  by_cases ha : c j = a
  · rw [card_erase_of_mem (mem_filter.mpr ⟨hi,hc.trans ha⟩),
      card_erase_of_mem (mem_filter.mpr ⟨hj,ha⟩), he]
  simp [erase_eq_of_notMem, hc, ha, he]

private lemma count_sum (h : counts c A = counts c B) (f g : Fin n → ℝ)
    (hfg : ∀ i ∈ A, ∀ j ∈ B, c i = c j → f i = g j) :
    ∑ i ∈ A, f i = ∑ j ∈ B, g j := by
  rw [← sum_fiberwise A c, ← sum_fiberwise B c]
  apply sum_congr rfl
  intro a _
  let U := A.filter fun i ↦ c i = a
  let V := B.filter fun i ↦ c i = a
  have he : U.card = V.card := congrFun h a
  let e : U ≃ V := Fintype.equivOfCardEq (by simpa using he)
  rw [← sum_attach U, ← sum_attach V]
  apply Fintype.sum_equiv e
  intro i
  obtain ⟨hi,hci⟩ := mem_filter.mp i.property
  obtain ⟨hj,hcj⟩ := mem_filter.mp (e i).property
  exact hfg _ hi _ hj (hci.trans hcj.symm)

/-- General Bellman values are invariant under matching labels of the same law. -/
theorem bellman_counts (I : General.Instance n)
    (hc : ∀ i j, c i = c j → I.law i = I.law j) (t : ℕ) (h : counts c A = counts c B) :
    General.bellman I t A = General.bellman I t B := by
  induction t generalizing A B with
  | zero => rfl
  | succ t ih =>
    rw [General.bellman, General.bellman, General.nextMean, General.nextMean, count_card h]
    congr 1
    apply count_sum h
    intro i hi j hj hij
    rw [hc i j hij, ih (count_erase h hi hj hij)]

open ProphetSeparation.Flags

/-- The padded comparison value depends on the slot count and the designated
multiplicities. In particular, swapping same-law designated labels preserves it. -/
theorem comparison_counts (J : Instance n) (K : Finset (Fin n)) (p t : ℕ)
    (hc : ∀ i j, c i = c j → J i = J j) (h : counts c A = counts c B) :
    (padded J K p).V t (A.map (Fin.castAddEmb (p+1))) =
      (padded J K p).V t (B.map (Fin.castAddEmb (p+1))) := by
  induction t generalizing A B with
  | zero => rfl
  | succ t ih =>
    rw [Board.V, Board.V, card_map, card_map, count_card h, ih h, sum_map, sum_map]
    congr 2
    apply count_sum h
    intro i hi j hj hij
    rw [real_law, real_law, hc i j hij, ← map_erase, ← map_erase, ih (count_erase h hi hj hij)]


private lemma erase_designated (K : Finset (Fin n)) (h : counts c (K ∩ A) = counts c (K ∩ B))
    {i : Fin n} (ha : i ∈ A) (hb : i ∈ B) :
    counts c ((K ∩ A).erase i) = counts c ((K ∩ B).erase i) := by
  by_cases hi : i ∈ K
  · exact count_erase h (mem_inter.mpr ⟨hi,ha⟩) (mem_inter.mpr ⟨hi,hb⟩) rfl
  rwa [erase_eq_of_notMem (by simp [hi]), erase_eq_of_notMem (by simp [hi])]

/-- Store the counters of remaining designated identities, one for each law.
The rank supplies the number of other arrivals. -/
theorem counter_implementation (I : General.Instance n) {π : Policy n}
    (hp : General.Admissible π) (K : Finset (Fin n)) (hk : K.card ≤ k)
    (c : Fin n → Fin d)
    (ht : ∀ (h g : History n) (i : Fin n), h.length = g.length →
      i ∈ remaining h → i ∈ remaining g →
      counts c ((K ∩ remaining h).erase i) = counts c ((K ∩ remaining g).erase i) →
      π h i = π g i) :
    ∃ C : Controller n 0 (2 ^ (d * Nat.clog 2 (k + 1))), C.dateFree ∧
      C.reward I none = General.reward I π := by
  have he : Fintype.card (Fin d → Fin (k + 1)) ≤
      Fintype.card (Fin (2 ^ (d * Nat.clog 2 (k + 1)))) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, mul_comm,
      pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  let v (A : Finset (Fin n)) (j : Fin d) : Fin (k+1) :=
    ⟨counts c (K ∩ A) j, Nat.lt_succ_of_le
      ((card_filter_le _ _).trans ((card_le_card inter_subset_left).trans hk))⟩
  let code (A : Finset (Fin n)) := e (v A)
  refine ⟨table _ hp ∅ (by simp) code, table_dateFree, table_reward I hp _ _ _ ?_⟩
  intro h g i hl _ hi hj hy _
  have hu : counts c (K ∩ remaining h) = counts c (K ∩ remaining g) := by
    funext j
    exact congrArg Fin.val (congrFun (e.injective hy) j)
  have ha := erase_designated K hu hi hj
  refine ⟨ht h g i hl hi hj ha, congrArg e ?_⟩
  funext j
  apply Fin.ext
  simpa only [v, inter_erase] using congrFun ha j

/-- Counter compression for the particular padded schedule, with the same
dyadic input transform and the same pointwise comparisons as the flag rule. -/
theorem scheduled_counters (I : General.Instance n) (J : Instance n)
    (hc : ∀ i j, c i = c j → J i = J j) (K : Finset (Fin n)) (hk : K.card ≤ k)
    (p : ℕ) (σ : ℕ → ℕ) (a : ℕ) :
    ∃ C : Controller n 0 (2 ^ (d * Nat.clog 2 (k + 1))), C.dateFree ∧
      C.reward I none = General.reward I ((scheduled J K hk p σ).rounded a).policy := by
  apply counter_implementation I ((scheduled J K hk p σ).admissible a) K hk c
  intro h g i hl _ _ he
  have hs (A : Finset (Fin n)) : K \ (K \ A) = K ∩ A := by ext; simp
  funext z
  simp only [Rule.policy, Rule.rounded, scheduled, hl, hs, comparison_counts J K p _ hc he]

/-- At full size, counters implement the optimal policy for general laws. -/
theorem optimal_counters (I : General.Instance n) (hI : LawTypes d I) :
    ∃ C : Controller n 0 (2 ^ (d * Nat.clog 2 (n + 1))), C.dateFree ∧
      C.reward I none = General.online I := by
  obtain ⟨c,hc⟩ := hI
  rw [← General.optimal_reward]
  apply counter_implementation I (General.optimal_admissible I) univ (by simp) c
  intro h g i _ _ _ he
  simp only [univ_inter] at he
  funext v
  simp only [General.optimal, count_card he, bellman_counts I hc _ he]

/-- Full designation also implements the exact optimum without writable memory. -/
theorem optimal_flags (I : General.Instance n) :
    ∃ C : Controller n n 1, C.dateFree ∧ C.flagsOnly ∧ C.reward I none = General.online I := by
  let r : Rule n n := ⟨univ, by simp, fun _ F i v ↦
    let A := (univ \ F).erase i
    decide (General.bellman I A.card A ≤ v)⟩
  have he : r.policy = General.optimal I := by
    have hu (A : Finset (Fin n)) : univ \ (univ \ A) = A := by ext; simp
    funext h i v
    simp only [r, Rule.policy, hu, General.optimal]
  simpa only [he, General.optimal_reward] using
    flag_inclusion I r (by rw [he]; exact General.optimal_admissible I)


/-- With one distinguished label of arbitrary law and one common rival law,
one writable bit attains the positional optimum. Rank gives the remaining count. -/
theorem one_bit (I : General.Instance n) (s : Fin n)
    (hs : ∀ i j, i ≠ s → j ≠ s → I.law i = I.law j) :
    ∃ C : Controller n 0 2, C.dateFree ∧ C.reward I none = General.online I := by
  let c (i : Fin n) : Fin 2 := if i = s then 0 else 1
  let code (A : Finset (Fin n)) : Fin 2 := if s ∈ A then 0 else 1
  have hc (i j : Fin n) (h : c i = c j) : I.law i = I.law j := by
    unfold c at h
    split at h <;> split at h <;> simp_all
    exact hs i j ‹_› ‹_›
  rw [← General.optimal_reward]
  refine ⟨table _ (General.optimal_admissible I) ∅ (by simp) code,
    table_dateFree, table_reward I _ _ _ _ ?_⟩
  intro h g i _ hsize hi hj he _
  have hm : s ∈ remaining h ↔ s ∈ remaining g := by
    unfold code at he
    split at he <;> split at he <;> simp_all
  have hz (A : Finset (Fin n)) : counts c A 0 = if s ∈ A then 1 else 0 := by
    have h : A.filter (fun i ↦ c i = 0) = if s ∈ A then {s} else ∅ := by
      ext i
      by_cases h : s ∈ A <;> by_cases e : i = s <;> simp [h,e,c]
    rw [counts, h]
    split <;> simp
  have hct (A : Finset (Fin n)) : A.card = counts c A 0 + counts c A 1 := by
    have hh : A.card = ∑ j, counts c A j :=
      card_eq_sum_card_fiberwise (f := c) fun _ _ ↦ mem_univ _
    simpa [Fin.sum_univ_two] using hh
  have heq : counts c (remaining h) = counts c (remaining g) := by
    have hz' : counts c (remaining h) 0 = counts c (remaining g) 0 := by
      simp only [hz, hm]
    rw [hct, hct, hz'] at hsize
    funext j
    rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
    · exact hz'
    · exact Nat.add_left_cancel hsize
  have ha := count_erase heq hi hj rfl
  constructor
  · funext v
    simp only [General.optimal, count_card ha, bellman_counts I hc _ ha]
  simp only [code, mem_erase, hm]

end ProphetSeparation.WidthBarrier

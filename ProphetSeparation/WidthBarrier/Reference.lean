module

public import ProphetSeparation.WidthBarrier.Construction
public import ProphetSeparation.WidthBarrier.Qualifications

/-!
# Reference decisions on a fixed calendar

Fixing the sure date determines the ordinary qualification test. The
reference payout, from the start or after any rejection, is the first
ordinary payment up to a deterministic deadline, with the sure payment
at the deadline if the rule would accept it.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open MeasureTheory Finset
open Set (Ioc Icc)
variable {n m N : ℕ}

namespace Test

variable (q : Test) {A : Finset (Fin n)} {z : Sample n} {t v : ℝ}

/-- Include the terminal payment b only in the absence of a qualification. -/
def terminal (A : Finset (Fin n)) (t v b : ℝ) (z : Sample n) :=
  q.firstPayment A t v z + q.noHit A t v z * b

def hits (t v : ℝ) (z : Sample n) (i : Fin n) : Prop :=
  z.1 i ∈ Ioc t v ∧ q.take (z.1 i) (z.2 i) = true


theorem terminal_miss (b : ℝ) (h : ∀ i ∈ A, ¬q.hits t v z i) :
    q.terminal A t v b z = b := by
  unfold hits at h
  have hf : q.firstPayment A t v z = 0 := by
    exact sum_eq_zero fun i hi ↦ by rw [paymentAt,ite_eq_right (h i hi),mul_zero]
  have hn : q.noHit A t v z = 1 :=
    prod_eq_one fun i hi ↦ ite_eq_right (h i hi)
  simp [terminal,hf,hn]

private lemma noHit_zero {j : Fin n} (hj : j ∈ A) (hh : q.hits t v z j) :
    q.noHit A t v z = 0 := prod_eq_zero hj (ite_eq_left hh)

theorem terminal_hit (b : ℝ) {j : Fin n} (hj : j ∈ A) (hh : q.hits t v z j)
    (he : ∀ i ∈ A, i ≠ j → q.hits t v z i → z.1 j < z.1 i) :
    q.terminal A t v b z = z.2 j := by
  have hn : q.noHit (A.erase j) t (z.1 j) z = 1 := by
    apply prod_eq_one
    intro i hi
    obtain ⟨hne,hi'⟩ := mem_erase.mp hi
    refine ite_eq_right fun hx ↦ ?_
    exact (he i hi' hne ⟨⟨hx.1.1,hx.1.2.trans hh.1.2⟩,hx.2⟩).not_ge hx.1.2
  rw [terminal,q.noHit_zero hj hh,zero_mul,add_zero,firstPayment,sum_eq_single_of_mem j hj]
  · unfold hits at hh
    rw [paymentAt,ite_eq_left hh,hn,one_mul]
  intro i hi hne
  by_cases hx : q.hits t v z i
  · have hm : q.hits t (z.1 i) z j := ⟨⟨hh.1.1,(he i hi hne hx).le⟩,hh.2⟩
    rw [paymentAt,q.noHit_zero (mem_erase.mpr ⟨hne.symm,hj⟩) hm,zero_mul]
  unfold hits at hx
  rw [paymentAt,ite_eq_right hx,mul_zero]

theorem terminal_integral (I : General.Instance n) (A : Finset (Fin n)) (b : ℝ)
    (ht : 0 ≤ t) (hv : v ∈ Icc t 1) :
    (∫ z, q.terminal A t v b z ∂sampleLaw I) =
      (∫ u in t..v, firstDensity A t (q.rate I) (q.payment I) u) +
        survival A t (q.rate I) v * b := by
  have hi : Integrable (q.firstPayment A t v) (sampleLaw I) :=
    integrable_finsetSum _ fun i _ ↦ q.paymentAt_integrable I A t v i
  unfold terminal
  rw [integral_add hi ((q.noHit_integrable I A t v).mul_const _),
    integral_mul_const,q.survival_eq I A ht hv,q.firstPayment_integral I A ht hv]

end Test

variable (G : BaseGame) (D : Pools n m N)

/-- Fixed ordinary acceptance test given the sure date s. The value at
the single date of a tie has no effect on the independent clocks. -/
def fixedTest (N : ℕ) (s : ℝ) : Test where
  take u x := if x = prize G N then true else if x = 0 then false else
    decide (threshold G.g s u < x)
  borel := by
    have ht : Measurable fun p : ℝ × ℝ ↦ threshold G.g s p.1 :=
      (threshold_measurable G.g).comp (measurable_const.prodMk measurable_fst)
    have he (p : ℝ × ℝ) : (if p.2 = prize G N then true else if p.2 = 0 then false else
        decide (threshold G.g s p.1 < p.2)) = true ↔ p.2 = prize G N ∨
          (p.2 ≠ 0 ∧ threshold G.g s p.1 < p.2) := by simp
    simp_rw [he]
    exact (measurableSet_eq_fun measurable_snd measurable_const).union
      ((measurableSet_eq_fun measurable_snd measurable_const).compl.inter
        (measurableSet_lt ht measurable_snd))

/-- When the sure label is already gone, s ≤ t and the terminal price is zero. -/
def suffix (N : ℕ) (A : Finset (Fin n)) (t s : ℝ) (z : Sample n) :=
  if t < s ∧ G.g.X (1-s) < G.g.a then (fixedTest G N s).terminal A t s G.g.a z
  else (fixedTest G N s).terminal A t 1 0 z

private def selected (z : Sample n) (i : Fin n) : Prop :=
  if i = D.s then G.g.X (1-z.1 D.s) < G.g.a
  else (fixedTest G N (z.1 D.s)).take (z.1 i) (z.2 i) = true

private lemma reference_fixed (hb : G.cap < prize G N) (z : Sample n)
    (ha : z.2 D.s = G.g.a) (hs : z.1 D.s ∈ Ioc (0:ℝ) 1)
    (h : List (Timed n)) (i : Fin n)
    (he : D.s ∈ h.map Prod.fst ↔ z.1 D.s < z.1 i) :
    reference G D h i (z.1 i) (z.2 i) = true ↔ selected G D z i := by
  by_cases hi : i = D.s
  · subst i
    have hx := (G.g.X_bounds (h := 1-z.1 D.s)
      ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1.le⟩).1
    by_cases he' : G.g.a = 0
    · simp [reference,ha,selected, he',not_lt.mpr hx,
        ((cap_nonneg G).trans_lt hb).ne]
    simp [reference,ha,selected, (G.sure_le.trans_lt hb).ne,he',curve]
  simp only [reference,hi,ne_eq,not_false_eq_true,he,not_lt,true_and,selected,
    ite_false,fixedTest,threshold,curve,decide_eq_true_eq,ite_apply]
  split_ifs <;> simp_all

private lemma first_selected (hb : G.cap < prize G N) (z : Sample n)
    (ha : z.2 D.s = G.g.a) (hs : z.1 D.s ∈ Ioc (0:ℝ) 1)
    (h : List (Timed n)) (l : List (Fin n))
    (ho : l.Pairwise fun i j ↦ z.1 i < z.1 j)
    (hc : D.s ∈ h.map Prod.fst ∨ D.s ∈ l)
    (hp : D.s ∈ h.map Prod.fst → ∀ i ∈ l, z.1 D.s < z.1 i) :
    let p := playTimed (reference G D) z.1 z.2 h l
    (p = 0 ∧ ∀ i ∈ l, ¬selected G D z i) ∨
      ∃ j ∈ l, selected G D z j ∧ p = z.2 j ∧
        ∀ i ∈ l, i ≠ j → selected G D z i → z.1 j < z.1 i := by
  induction l generalizing h with
  | nil => simp [playTimed]
  | cons i l ih =>
    obtain ⟨hord,ho⟩ := List.pairwise_cons.mp ho
    have he : D.s ∈ h.map Prod.fst ↔ z.1 D.s < z.1 i := by
      refine ⟨fun a ↦ hp a i List.mem_cons_self, fun hlt ↦ hc.resolve_right ?_⟩
      intro hmem
      rcases List.mem_cons.mp hmem with h1|h1
      · exact hlt.ne (congrArg z.1 h1)
      exact hlt.not_ge (hord _ h1).le
    dsimp only
    rw [playTimed]
    split
    next ht =>
      right
      refine ⟨i,List.mem_cons_self,(reference_fixed G D hb z ha hs h i he).mp ht,rfl,?_⟩
      exact fun j hj hji _ ↦ hord j ((List.mem_cons.mp hj).resolve_left hji)
    next ht =>
      have hn := mt (reference_fixed G D hb z ha hs h i he).mpr ht
      have he' : D.s ∈ ((i,z.1 i,z.2 i)::h).map Prod.fst ∨ D.s ∈ l := by
        simp only [List.map_cons,List.mem_cons] at *
        tauto
      have hp' : D.s ∈ ((i,z.1 i,z.2 i)::h).map Prod.fst → ∀ j ∈ l, z.1 D.s < z.1 j := by
        intro hmem j hj
        rcases List.mem_cons.mp hmem with h1|h1
        · exact (show D.s = i from h1) ▸ hord j hj
        exact (he.mp h1).trans (hord j hj)
      rcases ih _ ho he' hp' with h0|⟨j,hj,hj',hj'',hmin⟩
      · exact Or.inl ⟨h0.1,by simpa using And.intro hn h0.2⟩
      refine Or.inr ⟨j,List.mem_cons_of_mem i hj,hj',hj'',?_⟩
      intro r hr hne hr'
      rcases List.mem_cons.mp hr with rfl|hr
      · contradiction
      exact hmin r hr hne hr'


private lemma reference_suffix (hb : G.cap < prize G N) (z : Sample n)
    (ha : z.2 D.s = G.g.a) (hx : ∀ i, z.1 i ∈ Ioc (0:ℝ) 1)
    (t : ℝ) (A : Finset (Fin n)) (hs : D.s ∉ A)
    (hA : ∀ i ≠ D.s, t < z.1 i → i ∈ A)
    (h : List (Timed n)) (l : List (Fin n))
    (ho : l.Pairwise fun i j ↦ z.1 i < z.1 j)
    (hl : ∀ i, i ∈ l ↔ t < z.1 i)
    (he : D.s ∈ h.map Prod.fst ↔ z.1 D.s ≤ t) :
    playTimed (reference G D) z.1 z.2 h l = suffix G N A t (z.1 D.s) z := by
  let q := fixedTest G N (z.1 D.s)
  have hd (i) (hi : i ∈ A) : i ≠ D.s := by rintro rfl; contradiction
  have hp (v : ℝ) (i) (hi : i ∈ A) (hit : q.hits t v z i) :
      i ∈ l ∧ selected G D z i :=
    ⟨(hl i).mpr hit.1.1,by rw [selected,ite_eq_right (hd i hi)]; exact hit.2⟩
  have hc := first_selected G D hb z ha (hx D.s) h l ho
    (by rw [he,hl]; exact le_or_gt _ _)
    (fun hm i hi ↦ (he.mp hm).trans_lt ((hl i).mp hi))
  have hsure : selected G D z D.s ↔ G.g.X (1-z.1 D.s) < G.g.a := by simp [selected]
  unfold suffix
  rcases hc with ⟨h0,hn⟩|⟨j,hj,hj',hj'',hmin⟩
  · have he' : ¬(t < z.1 D.s ∧ G.g.X (1-z.1 D.s) < G.g.a) :=
      fun h ↦ hn _ ((hl _).mpr h.1) (hsure.mpr h.2)
    rw [ite_eq_right he',h0]
    exact (q.terminal_miss 0 fun i hi hit ↦ hn i (hp _ i hi hit).1 (hp _ i hi hit).2).symm
  rw [hj'']
  by_cases hjs : j = D.s
  · subst j
    rw [ite_eq_left (And.intro ((hl _).mp hj) (hsure.mp hj')),ha]
    refine (q.terminal_miss _ fun i hi hit ↦ ?_).symm
    have hu := hp _ i hi hit
    exact (hmin i hu.1 (hd i hi) hu.2).not_ge hit.1.2
  have hJ := hA j hjs ((hl j).mp hj)
  have ht : q.take (z.1 j) (z.2 j) = true := by
    rw [selected,ite_eq_right hjs] at hj'
    exact hj'
  have hw (v b : ℝ) (hv : z.1 j ≤ v) : q.terminal A t v b z = z.2 j :=
    q.terminal_hit b hJ ⟨⟨(hl j).mp hj,hv⟩,ht⟩
      (fun i hi hne hit ↦ hmin i (hp _ i hi hit).1 hne (hp _ i hi hit).2)
  split
  next htake =>
    exact (hw _ _ (hmin _ ((hl _).mpr htake.1) (Ne.symm hjs) (hsure.mpr htake.2)).le).symm
  exact (hw _ _ (hx j).2).symm

private lemma regular_dates (hN : 0 < N) (hb : G.cap < prize G N) :
    ∀ᵐ z ∂sampleLaw (unrounded G D hN hb), Function.Injective z.1 ∧
      (∀ i, z.1 i ∈ Ioc (0:ℝ) 1) ∧ z.2 D.s = G.g.a := by
  let I := unrounded G D hN hb
  have ht : ∀ᵐ x ∂dates n, ∀ i, x i ∈ Ioc (0:ℝ) 1 := ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ dateLaw) i).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Ioc)
  have hs : ∀ᵐ x ∂I.law D.s, x = G.g.a := by simp [I,unrounded,offerLaw]
  exact (Measure.quasiMeasurePreserving_fst.ae distinct_dates).and
    ((Measure.quasiMeasurePreserving_fst.ae ht).and (Measure.quasiMeasurePreserving_snd.ae
      ((measurePreserving_eval I.law D.s).quasiMeasurePreserving.ae hs)))

private lemma sorted_pairwise {x : Draw n} (hx : Function.Injective x) :
    (List.ofFn (Tuple.sort x)).Pairwise fun i j ↦ x i < x j :=
  List.pairwise_ofFn.mpr ((Tuple.monotone_sort x).strictMono_of_injective
    (hx.comp (Tuple.sort x).injective))

/-- The initial reward uses every ordinary label. -/
theorem payoff_suffix (hN : 0 < N) (hb : G.cap < prize G N) :
    ∀ᵐ z ∂sampleLaw (unrounded G D hN hb), payoff (reference G D) z =
      suffix G N (D.R ∪ D.Z) 0 (z.1 D.s) z := by
  filter_upwards [regular_dates G D hN hb] with z hz
  obtain ⟨hinj,hx,ha⟩ := hz
  refine reference_suffix G D hb z ha hx _ _ (by simp [D.cover])
    (fun i hi _ ↦ by simp [D.cover,hi]) [] _ (sorted_pairwise hinj) ?_ ?_
  · intro i
    exact iff_of_true ((List.mem_ofFn' _ _).mpr ((Tuple.sort _).surjective _)) (hx i).1
  simp [(hx D.s).1.not_ge]

/-- After a rejection discard the current label, even if it is the sure
one. The fixed calendar continues to determine the acceptance test. -/
theorem following_suffix (hN : 0 < N) (hb : G.cap < prize G N) (j : Fin n) :
    ∀ᵐ z ∂sampleLaw (unrounded G D hN hb), following (reference G D) j z =
      suffix G N ((D.R ∪ D.Z).erase j) (z.1 j) (z.1 D.s) z := by
  filter_upwards [regular_dates G D hN hb] with z hz
  obtain ⟨hinj,hx,ha⟩ := hz
  have hm (i) : i ∈ List.ofFn (Tuple.sort z.1) :=
    (List.mem_ofFn' _ _).mpr ((Tuple.sort _).surjective _)
  unfold following
  refine reference_suffix G D hb z ha hx _ _ (by simp [D.cover]) ?_ _ _
    ((sorted_pairwise hinj).filter _) (fun i ↦ by simp [hm]) ?_
  · intro i hi hi'
    have hj : i ≠ j := fun h ↦ hi'.ne (congrArg z.1 h.symm)
    simp [D.cover,hi,hj]
  simp [history, prior, List.map_map, Function.comp_def,hm,le_iff_eq_or_lt,hinj.eq_iff]

theorem suffix_congr {A : Finset (Fin n)} {z y : Sample n} (t s : ℝ)
    (he : ∀ i ∈ A, z.1 i = y.1 i ∧ z.2 i = y.2 i) :
    suffix G N A t s z = suffix G N A t s y := by
  have hn (q : Test) (B : Finset (Fin n)) (hB : B ⊆ A) (u : ℝ) :
      q.noHit B t u z = q.noHit B t u y :=
    prod_congr rfl fun i hi ↦ by rw [(he i (hB hi)).1,(he i (hB hi)).2]
  have ht (q : Test) (u b : ℝ) :
      q.terminal A t u b z = q.terminal A t u b y := by
    rw [Test.terminal, Test.terminal, hn q A (by rfl)]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    rw [Test.paymentAt,Test.paymentAt,(he i hi).1,(he i hi).2,hn q _ (erase_subset i A)]
  unfold suffix
  split <;> exact ht _ _ _

/-- Expected suffix payoff when ordinary labels retain unconditional
independent clocks, with dates through t discarded. -/
def fixedReward (I : General.Instance n) (N : ℕ) (A : Finset (Fin n)) (t s : ℝ) :=
  ∫ z, suffix G N A t s z ∂sampleLaw I

/-- Average the fixed-calendar formula over the independent sure clock.
The unrounded input includes all independent mark draws and upgrades. -/
theorem reference_average (hN : 0 < N) (hb : G.cap < prize G N) :
    let I := unrounded G D hN hb
    let F := fixedReward G I N (D.R ∪ D.Z) 0
    Integrable F dateLaw ∧ timedReward I (reference G D) = ∫ s, F s ∂dateLaw := by
  let I := unrounded G D hN hb
  let f := payoff (reference G D)
  let p (z : ℝ × Sample n) : Sample n := (Function.update z.2.1 D.s z.1,z.2.2)
  let T (z : ℝ × Sample n) := suffix G N (D.R ∪ D.Z) 0 z.1 z.2
  have hp : MeasurePreserving p (dateLaw.prod (sampleLaw I)) (sampleLaw I) := by
    have h := (refresh (fun _ : Fin n ↦ dateLaw) D.s).comp Measure.measurePreserving_swap
    exact (h.prod (MeasurePreserving.id (Measure.pi I.law))).comp
      (measurePreserving_prodAssoc dateLaw (dates n) (Measure.pi I.law)).symm
  have he : f ∘ p =ᵐ[dateLaw.prod (sampleLaw I)] T := by
    filter_upwards [hp.quasiMeasurePreserving.ae (payoff_suffix G D hN hb)] with z hz
    refine hz.trans ?_
    have hx : (p z).1 D.s = z.1 := Function.update_self _ _ _
    rw [hx]
    apply suffix_congr
    intro i hi
    have h : i ≠ D.s := (mem_erase.mp (D.cover ▸ hi : i ∈ univ.erase D.s)).1
    exact ⟨Function.update_of_ne h _ _, rfl⟩
  have hi := payoff_integrable _ I (reference_borel G D)
  have hT := ((hp.integrable_comp hi.aestronglyMeasurable).mpr hi).congr he
  refine ⟨hT.integral_prod_left,?_⟩
  have hm := integral_map hp.measurable.aemeasurable (f := f)
    (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)
  rw [hp.map_eq] at hm
  exact hm.trans ((integral_congr_ae he).trans (integral_prod _ hT))


/-- Affine rescaling of fresh independent dates to the suffix. -/
def futureDates (t : ℝ) (x : Draw n) : Draw n := fun i ↦ t + (1-t)*x i

/-- The subset B contains exactly the pending ordinary labels. If the
sure label is also pending, its date is rescaled independently. -/
def futurePay (t : ℝ) (u : Bool) (B : Finset (Fin n)) (z : Sample n) :=
  suffix G N B t (if u then futureDates t z.1 D.s else t) (futureDates t z.1,z.2)

/-- Expected reference payoff given the pending subset and sure status. -/
def subsetValue (hN : 0 < N) (hb : G.cap < prize G N) (t : ℝ) (u : Bool)
    (B : Finset (Fin n)) :=
  ∫ z, futurePay G D t u B z ∂sampleLaw (unrounded G D hN hb)

section Measurability
variable {Ω : Type*} [MeasurableSpace Ω] {s r x : Ω → ℝ}

private lemma takes_meas (hs : Measurable s) (hr : Measurable r) (hx : Measurable x) :
    MeasurableSet {z | (fixedTest G N (s z)).take (r z) (x z) = true} := by
  have ht := (threshold_measurable G.g).comp (hs.prodMk hr)
  have he (z) : (fixedTest G N (s z)).take (r z) (x z) = true ↔
      x z = prize G N ∨ (x z ≠ 0 ∧ threshold G.g (s z) (r z) < x z) := by
    simp [fixedTest]
  simp_rw [he]
  exact (measurableSet_eq_fun hx measurable_const).union
    ((measurableSet_eq_fun hx measurable_const).compl.inter (measurableSet_lt ht hx))

variable {p : Ω → Sample n} {v : Ω → ℝ}

private lemma noHit_meas (N : ℕ) (A : Finset (Fin n)) (t : ℝ)
    (hs : Measurable s) (hv : Measurable v) (hp : Measurable p) :
    Measurable fun z ↦ (fixedTest G N (s z)).noHit A t (v z) (p z) := by
  apply Finset.measurable_fun_prod
  intro i _
  have hr := (measurable_pi_apply i).comp hp.fst
  have hx := (measurable_pi_apply i).comp hp.snd
  exact Measurable.ite
    (((measurableSet_lt measurable_const hr).inter (measurableSet_le hr hv)).inter
      (takes_meas G hs hr hx)) measurable_const measurable_const

private lemma terminal_meas (N : ℕ) (A : Finset (Fin n)) (t b : ℝ)
    (hs : Measurable s) (hv : Measurable v) (hp : Measurable p) :
    Measurable fun z ↦ (fixedTest G N (s z)).terminal A t (v z) b (p z) := by
  refine Measurable.add ?_ ((noHit_meas G N A t hs hv hp).mul_const b)
  apply Finset.measurable_fun_sum
  intro i _
  have hr := (measurable_pi_apply i).comp hp.fst
  have hx := (measurable_pi_apply i).comp hp.snd
  exact (noHit_meas G N (A.erase i) t hs hr hp).mul
    (Measurable.ite (((measurableSet_lt measurable_const hr).inter (measurableSet_le hr hv)).inter
      (takes_meas G hs hr hx)) hx measurable_const)

theorem suffix_measurable (N : ℕ) (A : Finset (Fin n)) (t : ℝ)
    (hs : Measurable s) (hp : Measurable p) :
    Measurable fun z ↦ suffix G N A t (s z) (p z) :=
  Measurable.ite ((measurableSet_lt measurable_const hs).inter
    (measurableSet_lt ((X_meas G.g).comp (measurable_const.sub hs)) measurable_const))
    (terminal_meas G N A t G.g.a hs hs hp) (terminal_meas G N A t 0 hs measurable_const hp)

end Measurability

theorem suffix_bound (B : Finset (Fin n)) (t s : ℝ) (z : Sample n) :
    ‖suffix G N B t s z‖ ≤ (∑ i ∈ B, ‖z.2 i‖) + G.g.a := by
  have hu (q : Test) (v b : ℝ) (hb : ‖b‖ ≤ G.g.a) :
      ‖q.terminal B t v b z‖ ≤ (∑ i ∈ B, ‖z.2 i‖) + G.g.a := by
    have hn (A t v) : ‖q.noHit A t v z‖ ≤ 1 :=
      (Real.norm_of_nonneg (q.noHit_bounds A t v z).1).le.trans (q.noHit_bounds A t v z).2
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
      rw [Test.paymentAt,norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hn _ _ _)).trans ?_
      split <;> simp
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hn _ _ _)).trans hb
  unfold suffix
  split
  · exact hu _ _ _ (Real.norm_of_nonneg G.g.price).le
  exact hu _ _ _ (by simpa using G.g.price)

theorem futurePay_integrable (hN : 0 < N) (hb : G.cap < prize G N) (t : ℝ) (u : Bool)
    (B : Finset (Fin n)) :
    Integrable (futurePay G D t u B) (sampleLaw (unrounded G D hN hb)) := by
  let I := unrounded G D hN hb
  have hi (i : Fin n) : Integrable (fun z : Sample n ↦ ‖z.2 i‖) (sampleLaw I) :=
    ((((measurePreserving_eval I.law i).integrable_comp
      (General.integrable_offer I i).aestronglyMeasurable).mpr
        (General.integrable_offer I i)).comp_snd (dates n)).norm
  refine ((integrable_finsetSum B (fun i _ ↦ hi i)).add (integrable_const G.g.a)).mono' ?_
    (ae_of_all _ fun z ↦ suffix_bound G B _ _ _)
  apply Measurable.aestronglyMeasurable
  unfold futurePay
  apply suffix_measurable
  · unfold futureDates
    split <;> fun_prop
  refine Measurable.prodMk (Measurable.of_eval fun i ↦ ?_) measurable_snd
  unfold futureDates
  fun_prop

end ProphetSeparation.WidthBarrier

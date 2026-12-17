module

public import ProphetSeparation.WidthBarrier.Reference
public import ProphetSeparation.WidthBarrier.CountMoments
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Insertion coupling for a pending population

`insertion` represents the expected suffix payoff by a function of the two
population sizes. We use the same dates and marks for all four subsets in a
second difference. Each inserted mark costs one factor of its activation weight.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WidthBarrier
open MeasureTheory Finset

variable {n m N : ℕ}

private lemma within_pool {P A B : Finset (Fin n)} (ha : A ⊆ P) (hb : B ⊆ P)
    (he : A.card = B.card) :
    ∃ σ : Equiv.Perm (Fin n), A.map σ.toEmbedding = B ∧
      (∀ i ∈ P, σ i ∈ P) ∧ ∀ i ∉ P, σ i = i := by
  let e := A.equivOfCardEq he
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (fun i : A ↦ (⟨i, ha i.2⟩ : P)) (fun i : A ↦ (⟨e i, hb (e i).2⟩ : P))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun i : P ↦ (i : Fin n)) h))
    (fun _ _ h ↦ e.injective (Subtype.ext (congrArg (fun i : P ↦ (i : Fin n)) h)))
  let σ := π.extendDomain (Equiv.refl P)
  refine ⟨σ, eq_of_subset_of_card_le ?_ (by simp [he]), ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
    change σ i ∈ B
    unfold σ
    rw [Equiv.Perm.extendDomain_apply_subtype _ _ (ha hi)]
    exact (congrArg (fun i : P ↦ (i : Fin n)) (hπ ⟨i,hi⟩)).symm ▸ (e ⟨i,hi⟩).2
  · intro i hi
    unfold σ
    rw [Equiv.Perm.extendDomain_apply_subtype _ _ hi]
    exact Subtype.property _
  exact fun _ hi ↦ π.extendDomain_apply_not_subtype _ hi

private lemma rename_terminal (q : Test) (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (t v b : ℝ) (z y : Sample n)
    (h : ∀ i, y.1 (σ i) = z.1 i ∧ y.2 (σ i) = z.2 i) :
    q.terminal (A.map σ.toEmbedding) t v b y = q.terminal A t v b z := by
  have hn (B : Finset (Fin n)) (s : ℝ) :
      q.noHit (B.map σ.toEmbedding) t s y = q.noHit B t s z := by
    rw [Test.noHit, Test.noHit, prod_map]
    exact prod_congr rfl fun i _ ↦ by simp only [Equiv.coe_toEmbedding, (h i).1, (h i).2]
  rw [Test.terminal, Test.terminal, hn, Test.firstPayment, Test.firstPayment, sum_map]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Test.paymentAt, Test.paymentAt, ← map_erase, hn]
  simp only [Equiv.coe_toEmbedding, (h i).1, (h i).2]

variable (G : BaseGame) (D : Pools n m N) (hN : 0 < N) (hb : G.cap < prize G N)
  (t : ℝ) (u : Bool)

private lemma rename_value (σ : Equiv.Perm (Fin n)) (hs : σ D.s = D.s)
    (hl : ∀ i, offerLaw G D (σ i) = offerLaw G D i) (A : Finset (Fin n)) :
    subsetValue G D hN hb t u (A.map σ.toEmbedding) = subsetValue G D hN hb t u A := by
  let I := unrounded G D hN hb
  have hm : MeasurePreserving (fun x : Draw n ↦ x ∘ σ.symm)
      (Measure.pi I.law) (Measure.pi I.law) := by
    have he : (fun x : Draw n ↦ x ∘ σ.symm) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) σ) := by
      funext x i
      obtain ⟨j,rfl⟩ := σ.surjective i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    rw [he]
    have hp := measurePreserving_piCongrLeft (α := fun _ ↦ ℝ) I.law σ
    rwa [show (fun i ↦ I.law (σ i)) = I.law from funext hl] at hp
  have hp := (permute_dates σ).prod hm
  have hi := futurePay_integrable G D hN hb t u (A.map σ.toEmbedding)
  have he := integral_map hp.measurable.aemeasurable (f := futurePay G D t u (A.map σ.toEmbedding))
    (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)
  rw [hp.map_eq] at he
  refine he.trans (integral_congr_ae (ae_of_all _ fun z ↦ ?_))
  have hs' : σ.symm D.s = D.s := σ.symm_apply_eq.mpr hs.symm
  simp only [futurePay, Prod.map_fst, Prod.map_snd, futureDates, Function.comp_apply, hs']
  unfold suffix
  split_ifs <;> apply rename_terminal <;> intro i <;> simp [futureDates]

private lemma same_pool {P A B C : Finset (Fin n)} (hs : D.s ∉ P)
    (hl : ∀ i ∈ P, ∀ j ∈ P, offerLaw G D i = offerLaw G D j)
    (ha : A ⊆ P) (hb' : B ⊆ P) (hc : Disjoint C P) (he : A.card = B.card) :
    subsetValue G D hN hb t u (A ∪ C) = subsetValue G D hN hb t u (B ∪ C) := by
  obtain ⟨σ, hσ, hmem, hfix⟩ := within_pool ha hb' he
  have hm : C.map σ.toEmbedding = C := by
    refine eq_of_subset_of_card_le (fun i hi ↦ ?_) (by simp)
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    change σ j ∈ C
    rwa [hfix j (disjoint_left.mp hc hj)]
  have hσl (i) : offerLaw G D (σ i) = offerLaw G D i := by
    by_cases hi : i ∈ P
    · exact hl _ (hmem _ hi) _ hi
    rw [hfix _ hi]
  rw [← rename_value G D hN hb t u σ (hfix _ hs) hσl (A ∪ C), map_union, hσ, hm]

private lemma represent :
    ∃ f : ℕ → ℕ → ℝ, ∀ R ⊆ D.R, ∀ Z ⊆ D.Z,
      subsetValue G D hN hb t u (R ∪ Z) = f R.card Z.card := by
  have chooseSet (P : Finset (Fin n)) (k : ℕ) :
      ∃ A ⊆ P, A.card = min k P.card := exists_subset_card_eq (min_le_right _ _)
  choose pick sub card using chooseSet
  refine ⟨fun i j ↦ subsetValue G D hN hb t u (pick D.R i ∪ pick D.Z j), ?_⟩
  intro R hr Z hz
  dsimp only
  have hr' : ∀ i ∈ D.R, ∀ j ∈ D.R, offerLaw G D i = offerLaw G D j := by
    intro i hi j hj
    simp [offerLaw, D.special_ne hi, D.special_ne hj, intensity, hi, hj]
  have hz' : ∀ i ∈ D.Z, ∀ j ∈ D.Z, offerLaw G D i = offerLaw G D j := by
    intro i hi j hj
    simp [offerLaw, D.background_ne hi, D.background_ne hj, intensity,
      disjoint_right.mp D.apart hi, disjoint_right.mp D.apart hj]
  rw [same_pool G D hN hb t u (fun h ↦ D.special_ne h rfl) hr' hr
    (sub D.R R.card) (D.apart.symm.mono_left hz) (by rw [card, min_eq_left (card_le_card hr)]),
    union_comm _ Z, union_comm _ (pick D.Z Z.card)]
  exact same_pool G D hN hb t u (fun h ↦ D.background_ne h rfl) hz' hz (sub D.Z Z.card)
    (D.apart.mono_left (sub _ _)) (by rw [card, min_eq_left (card_le_card hz)])

private def weight (x : ℝ) := if x = 0 then (0:ℝ) else 1 + |x|

private lemma weight_nn (x : ℝ) : 0 ≤ weight x := by
  unfold weight
  split <;> positivity

private lemma weight_int {μ : Measure ℝ} [IsFiniteMeasure μ] {C : ℝ}
    (h : ∀ᵐ x ∂μ, x ∈ Set.Icc (0:ℝ) C) : Integrable weight μ := by
  have hm : Measurable weight :=
    Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const (measurable_const.add (by fun_prop))
  refine Integrable.of_bound hm.aestronglyMeasurable (1+C) ?_
  filter_upwards [h] with x hx
  rw [Real.norm_of_nonneg (weight_nn _), weight, abs_of_nonneg hx.1]
  split <;> linarith [hx.1,hx.2]

private def budget :=
  (1 + G.cap) * (G.slice.mass + (residualIntensity G).real Set.univ) + (1 + G.g.d)

private lemma budget_pos : 0 < budget G := by
  have := cap_nonneg G
  have := G.drift_pos
  have := G.slice.mass_pos
  unfold budget
  positivity

private lemma ordinary_cost (i : Fin n) :
    Integrable weight (maximumLaw (intensity G D i)) ∧
    (∫ x, weight x ∂maximumLaw (intensity G D i)) ≤
      (1 + G.cap) * (intensity G D i).real Set.univ := by
  let μ := maximumLaw (intensity G D i)
  have hs : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 G.cap := by
    refine maximumLaw_ae _ ⟨le_rfl, cap_nonneg G⟩ ?_
    filter_upwards [intensity_positive G D i, (intensity_ac G D i).ae_le G.marks_le]
      with x hx hle
    exact ⟨hx.le, hle⟩
  have hw := weight_int hs
  refine ⟨hw, ?_⟩
  have hi : Integrable ((Set.Ioi 0).indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const _).indicator measurableSet_Ioi
  refine (integral_mono_ae hw (hi.const_mul (1+G.cap)) ?_).trans ?_
  · filter_upwards [hs] with x hx
    rcases hx.1.eq_or_lt with h | h
    · simp [← h, weight]
    rw [Set.indicator_of_mem h, weight, ite_eq_right h.ne', abs_of_pos h]
    simpa using hx.2
  · rw [integral_const_mul, integral_indicator_one measurableSet_Ioi,
      maximumLaw_positive_mass _ (intensity_positive G D i)]
    have he := Real.add_one_le_exp (-(intensity G D i).real Set.univ)
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [cap_nonneg G])

private def cost (i : Fin n) := ∫ x, weight x ∂offerLaw G D i

private lemma cost_nn (i : Fin n) : 0 ≤ cost G D i := integral_nonneg weight_nn

private lemma cost_special (i : Fin n) (hi : i ∈ D.R) :
    cost G D i ≤ budget G / m := by
  have hc := cap_nonneg G
  have hd := G.drift_pos
  have hm := G.slice.mass_pos
  unfold cost
  rw [offerLaw, ite_eq_right (D.special_ne hi), ite_eq_left hi]
  refine (ordinary_cost G D i).2.trans ?_
  rw [intensity, ite_eq_left hi, specialIntensity, Measure.real, smul_apply, measure_univ,
    smul_eq_mul, mul_one, ENNReal.toReal_ofReal (by positivity), ← mul_div_assoc]
  unfold budget
  gcongr
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right measureReal_nonneg)
    (by positivity)) (le_add_of_nonneg_right (by positivity))

include hN in
private lemma cost_background (i : Fin n) (hi : i ∈ D.Z) :
    cost G D i ≤ budget G / N := by
  have hc := cap_nonneg G
  have hd := G.drift_pos
  have hm := G.slice.mass_pos
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hp := prizeChance_mem hN
  have hni := disjoint_right.mp D.apart hi
  obtain ⟨hiw, hle⟩ := ordinary_cost G D i
  unfold cost
  rw [offerLaw, ite_eq_right (D.background_ne hi), ite_eq_right hni, upgrade,
    integral_add_measure (hiw.smul_measure (by finiteness))
      ((integrable_dirac (f := weight) (by finiteness)).smul_measure (by finiteness)),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal hp.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2),
    smul_eq_mul, smul_eq_mul, budget, add_div]
  refine add_le_add ?_ ?_
  · refine (mul_le_of_le_one_left (integral_nonneg weight_nn)
      (sub_le_self _ hp.1)).trans (hle.trans ?_)
    rw [intensity, ite_eq_right hni, backgroundIntensity, Measure.real, smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rw [mul_div_assoc, one_div, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left hm.le) (by positivity)) (by positivity)
  · have hb' : 0 < prize G N := by unfold prize; positivity
    rw [weight, ite_eq_right hb'.ne', abs_of_pos hb', prizeChance, prize]
    field_simp
    linarith

include hN in
private lemma cost_sum (hm : 0 < m) (B : Finset (Fin n)) (hB : B ⊆ D.R ∪ D.Z) :
    ∑ i ∈ B, cost G D i ≤ 2 * budget G := by
  refine (sum_le_sum_of_subset_of_nonneg hB (fun i _ _ ↦ cost_nn G D i)).trans ?_
  rw [sum_union D.apart]
  refine (add_le_add (sum_le_sum (cost_special G D))
    (sum_le_sum (cost_background G D hN))).trans ?_
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, D.cardR, D.cardZ,
    mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0), mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
  exact (two_mul _).symm.le

private def factors (S : Finset (Fin n)) (z : Sample n) :=
  ∏ i ∈ S, weight (z.2 i)

private lemma independent (S : Finset (Fin n)) :
    Integrable (factors S) (sampleLaw (unrounded G D hN hb)) ∧
    (∫ z, factors S z ∂sampleLaw (unrounded G D hN hb)) = ∏ i ∈ S, cost G D i := by
  have := offerLaw_prob G D hN
  let f (i : Fin n) (v : ℝ) := if i ∈ S then weight v else 1
  have hi (i) : Integrable (f i) (offerLaw G D i) := by
    by_cases h : i ∈ S
    · simpa [f,h] using weight_int (offerLaw_range G D hb i)
    simp [f,h]
  have e : factors S = fun z : Sample n ↦ ∏ i, f i (z.2 i) := by
    funext z
    exact (prod_ite_mem_eq S (fun i ↦ weight (z.2 i))).symm
  rw [e]
  refine ⟨(Integrable.fintype_prod hi).comp_snd (dates n), ?_⟩
  change (∫ z : Sample n, (fun x : Draw n ↦ ∏ i, f i (x i)) z.2
    ∂(dates n).prod (Measure.pi (offerLaw G D))) = _
  refine (integral_fun_snd (μ := dates n) (ν := Measure.pi (offerLaw G D))
    (fun x : Draw n ↦ ∏ i, f i (x i))).trans ?_
  rw [probReal_univ, one_smul, integral_fintype_prod_eq_prod f,
    ← prod_ite_mem_eq S (cost G D)]
  refine prod_congr rfl fun i _ ↦ ?_
  by_cases h : i ∈ S <;> simp [f,h,cost]

private def charge (B S : Finset (Fin n)) (z : Sample n) :=
  factors S z * (2 + G.g.a + ∑ i ∈ B, weight (z.2 i))

private def scale := 2 + G.g.a + 2 * budget G

private lemma scale_pos : 0 < scale G := by
  have := budget_pos G
  have := G.g.price
  unfold scale
  positivity

include hN hb in
private lemma charge_bound (hm : 0 < m) {B S : Finset (Fin n)}
    (hB : B ⊆ D.R ∪ D.Z) (hs : Disjoint B S) :
    Integrable (charge G B S) (sampleLaw (unrounded G D hN hb)) ∧
    (∫ z, charge G B S z ∂sampleLaw (unrounded G D hN hb)) ≤
      (∏ i ∈ S, cost G D i) * scale G := by
  have h (i) (hi : i ∈ B) := disjoint_left.mp hs hi
  have e (z : Sample n) : charge G B S z =
      factors S z * (2 + G.g.a) + ∑ i ∈ B, factors (insert i S) z := by
    rw [charge, mul_add, mul_sum]
    congr 1
    exact sum_congr rfl fun i hi ↦ by rw [factors, factors, prod_insert (h i hi), mul_comm]
  have hi := (independent G D hN hb S).1.mul_const (2 + G.g.a)
  have hj (i) (_ : i ∈ B) := (independent G D hN hb (insert i S)).1
  simp_rw [show charge G B S = _ from funext e]
  refine ⟨hi.add (integrable_finsetSum _ hj), ?_⟩
  rw [integral_add hi (integrable_finsetSum _ hj), integral_mul_const,
    (independent G D hN hb S).2, integral_finsetSum _ hj, scale, mul_add _ _ (2 * budget G)]
  refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left (cost_sum G D hN hm B hB)
    (prod_nonneg fun i _ ↦ cost_nn G D i)))
  rw [mul_sum]
  exact sum_le_sum fun i hi ↦ by
    rw [(independent G D hN hb _).2, prod_insert (h i hi), mul_comm]

private lemma charge_nn (B S : Finset (Fin n)) (z : Sample n) : 0 ≤ charge G B S z :=
  mul_nonneg (prod_nonneg fun _ _ ↦ weight_nn _)
    (add_nonneg (add_nonneg (by norm_num) G.g.price) (sum_nonneg fun _ _ ↦ weight_nn _))

private lemma covered {B S A : Finset (Fin n)} (hs : Disjoint B S) (hc : S.card ≤ 2)
    (ha : A ⊆ B ∪ S) (z : Sample n) (hz : ∀ i ∈ S, z.2 i ≠ 0) :
    |futurePay G D t u A z| ≤ charge G B S z := by
  have hh (i) (hi : i ∈ S) : 1 ≤ weight (z.2 i) := by
    rw [weight, ite_eq_right (hz i hi)]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hp : 1 ≤ factors S z := one_le_prod₀ hh
  have hj : ∑ i ∈ S, weight (z.2 i) ≤ 2 * factors S z := by
    refine (sum_le_sum (g := fun _ ↦ factors S z) ?_).trans ?_
    · intro i hi
      simpa [factors] using prod_le_prod_of_subset_of_one_le₀ (f := fun j ↦ weight (z.2 j))
        (singleton_subset_iff.mpr hi) (fun _ _ ↦ weight_nn _) (fun j h _ ↦ hh j h)
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by linarith)
  have hle : ∑ i ∈ A, ‖z.2 i‖ ≤ ∑ i ∈ B ∪ S, weight (z.2 i) := by
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg ha (fun i _ _ ↦ weight_nn _))
    intro i _
    rw [Real.norm_eq_abs, weight]
    split
    · simp_all only [abs_zero, le_refl]
    · linarith
  rw [sum_union hs] at hle
  unfold futurePay
  rw [← Real.norm_eq_abs]
  refine (suffix_bound G A _ _ _).trans ?_
  have hm := le_mul_of_one_le_left (add_nonneg G.g.price
    (sum_nonneg (s := B) fun i _ ↦ weight_nn (z.2 i))) hp
  unfold charge
  dsimp only
  linarith

private lemma zero_terminal (q : Test) (A : Finset (Fin n)) (i : Fin n) (hi : i ∉ A)
    (v b : ℝ) (z : Sample n) (h : q.take (z.1 i) (z.2 i) = false) :
    q.terminal (insert i A) t v b z = q.terminal A t v b z := by
  have he (B : Finset (Fin n)) (hB : i ∉ B) (s : ℝ) :
      q.noHit (insert i B) t s z = q.noHit B t s z := by
    rw [Test.noHit, prod_insert hB, Test.miss]
    simp [h, Test.noHit]
  rw [Test.terminal, Test.terminal, he A hi, Test.firstPayment, Test.firstPayment,
    sum_insert hi, show q.paymentAt (insert i A) t v i z = 0 by simp [Test.paymentAt,h], zero_add]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
  rw [Test.paymentAt, Test.paymentAt, erase_insert_of_ne hji.symm,
    he _ (fun h' ↦ hi (mem_erase.mp h').2)]

include hb in
private lemma zero_insert {A : Finset (Fin n)} {i : Fin n} (hi : i ∉ A)
    {z : Sample n} (hz : z.2 i = 0) :
    futurePay G D t u (insert i A) z = futurePay G D t u A z := by
  have hp := (cap_nonneg G).trans_lt hb
  unfold futurePay suffix
  split_ifs <;> apply zero_terminal _ _ _ _ hi <;> simp [fixedTest, hz, hp.ne]

private lemma charge_integral (hm : 0 < m) {B S : Finset (Fin n)}
    (hB : B ⊆ D.R ∪ D.Z) (hs : Disjoint B S) {c : ℝ} (hc : 0 ≤ c)
    {f : Sample n → ℝ} (hi : Integrable f (sampleLaw (unrounded G D hN hb)))
    (hf : ∀ z, |f z| ≤ c * charge G B S z) :
    |∫ z, f z ∂sampleLaw (unrounded G D hN hb)| ≤ c * ((∏ i ∈ S, cost G D i) * scale G) := by
  obtain ⟨hj, he⟩ := charge_bound G D hN hb hm hB hs
  refine abs_integral_le_integral_abs.trans ((integral_mono hi.abs (hj.const_mul c) hf).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left he hc

private lemma one_insert (hm : 0 < m) {B : Finset (Fin n)} (hB : B ⊆ D.R ∪ D.Z)
    {i : Fin n} (hi : i ∉ B) :
    |subsetValue G D hN hb t u (insert i B) - subsetValue G D hN hb t u B| ≤
      2 * (cost G D i * scale G) := by
  have hs : Disjoint B {i} := disjoint_singleton_right.mpr hi
  have hj := futurePay_integrable G D hN hb t u
  unfold subsetValue
  rw [← integral_sub' (hj _) (hj _), ← prod_singleton (f := cost G D) i]
  refine charge_integral G D hN hb hm hB hs (by norm_num) ((hj _).sub (hj _)) ?_
  intro z
  simp only [Pi.sub_apply]
  by_cases hz : z.2 i = 0
  · rw [zero_insert G D hb t u hi hz, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (charge_nn _ _ _ _)
  have h := fun {A} (ha : A ⊆ B ∪ {i}) ↦ covered G D t u hs (by simp) ha z (by simpa)
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (h (by simp)) (h subset_union_left))

private lemma two_inserts (hm : 0 < m) {B : Finset (Fin n)} (hB : B ⊆ D.R ∪ D.Z)
    {i j : Fin n} (hi : i ∉ B) (hj : j ∉ B) (hij : i ≠ j) :
    |(subsetValue G D hN hb t u (insert i (insert j B)) - subsetValue G D hN hb t u (insert j B)) -
      (subsetValue G D hN hb t u (insert i B) - subsetValue G D hN hb t u B)| ≤
      4 * (cost G D i * cost G D j * scale G) := by
  have hs : Disjoint B {i,j} := by simp [hi,hj]
  have hw := futurePay_integrable G D hN hb t u
  unfold subsetValue
  rw [← integral_sub' (hw _) (hw _), ← integral_sub' (hw _) (hw _),
    ← integral_sub' ((hw _).sub (hw _)) ((hw _).sub (hw _)),
    ← show ∏ k ∈ ({i,j} : Finset _), cost G D k = cost G D i * cost G D j by simp [hij]]
  refine charge_integral G D hN hb hm hB hs (by norm_num)
    (((hw _).sub (hw _)).sub ((hw _).sub (hw _))) ?_
  intro z
  simp only [Pi.sub_apply]
  have hn := mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) (charge_nn G B {i,j} z)
  by_cases hzi : z.2 i = 0
  · rw [zero_insert G D hb t u (by simp [hi,hij] : i ∉ insert j B) hzi,
      zero_insert G D hb t u hi hzi, sub_self, sub_self, sub_self, abs_zero]
    exact hn
  by_cases hzj : z.2 j = 0
  · rw [insert_comm, zero_insert G D hb t u (by simp [hj,hij.symm] : j ∉ insert i B) hzj,
      zero_insert G D hb t u hj hzj, sub_self, abs_zero]
    exact hn
  have h := fun {A} (ha : A ⊆ B ∪ {i,j}) ↦
    covered G D t u hs (by simp [hij]) ha z (by simp [hzi,hzj])
  have hd (x y : ℝ) (hx : |x| ≤ charge G B {i,j} z) (hy : |y| ≤ charge G B {i,j} z) :
      |x-y| ≤ 2 * charge G B {i,j} z := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add hx hy)
  rw [show (4:ℝ) = 2 + 2 by norm_num, add_mul]
  exact (abs_sub _ _).trans (add_le_add
    (hd _ _ (h (by grind)) (h (by grind))) (hd _ _ (h (by grind)) (h subset_union_left)))

/-- At fixed time and sure status the expected future reward depends only on the
two pending counts. The difference bounds are uniform over all population sizes. -/
theorem insertion (G : BaseGame) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n m N : ℕ} (D : Pools n m N) (hN : 0 < N)
      (hb : G.cap < prize G N) (t : ℝ) (u : Bool), 2 ≤ m → m ≤ N → t ∈ Set.Ico (0:ℝ) 1 →
      ∃ f : ℕ → ℕ → ℝ, CountDifferences m N m N K f ∧
        ∀ R ⊆ D.R, ∀ Z ⊆ D.Z, subsetValue G D hN hb t u (R ∪ Z) = f R.card Z.card := by
  let K := 2 * budget G * scale G + 4 * budget G ^ 2 * scale G
  have hp := scale_pos G
  have hq := budget_pos G
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro n m N D hN hb t u hm _ _
  have hm' : 0 < m := by omega
  obtain ⟨f, hf⟩ := represent G D hN hb t u
  refine ⟨f, ?_, hf⟩
  have first (k : ℕ) (i : Fin n) (hi : cost G D i ≤ budget G / k) :
      2 * (cost G D i * scale G) ≤ K / k := by
    calc
      _ ≤ 2 * (budget G / k * scale G) := by gcongr
      _ = 2 * budget G * scale G / k := by ring
      _ ≤ K / k := div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (by positivity)
  constructor
  · intro r z hr hz
    obtain ⟨R, hR, er⟩ := exists_subset_card_eq (hr.le.trans_eq D.cardR.symm)
    obtain ⟨Z, hZ, ez⟩ := exists_subset_card_eq (hz.trans_eq D.cardZ.symm)
    obtain ⟨i, hi, hir⟩ := exists_mem_notMem_of_card_lt_card
      (show R.card < D.R.card by rwa [er, D.cardR])
    have hiz := mt (@hZ i) (disjoint_left.mp D.apart hi)
    have h := one_insert G D hN hb t u hm' (union_subset_union hR hZ)
      (show i ∉ R ∪ Z by simp [hir,hiz])
    rw [← insert_union, hf _ (insert_subset hi hR) _ hZ, hf _ hR _ hZ,
      card_insert_of_notMem hir, er, ez] at h
    exact h.trans (first _ i (cost_special G D i hi))
  · intro r z hr hz
    obtain ⟨R, hR, er⟩ := exists_subset_card_eq (hr.trans_eq D.cardR.symm)
    obtain ⟨Z, hZ, ez⟩ := exists_subset_card_eq (hz.le.trans_eq D.cardZ.symm)
    obtain ⟨i, hi, hiz⟩ := exists_mem_notMem_of_card_lt_card
      (show Z.card < D.Z.card by rwa [ez, D.cardZ])
    have hir := mt (@hR i) (disjoint_right.mp D.apart hi)
    have h := one_insert G D hN hb t u hm' (union_subset_union hR hZ)
      (show i ∉ R ∪ Z by simp [hir,hiz])
    rw [← union_insert, hf _ hR _ (insert_subset hi hZ), hf _ hR _ hZ,
      card_insert_of_notMem hiz, er, ez] at h
    exact h.trans (first _ i (cost_background G D hN i hi))
  · intro r z hr hz
    obtain ⟨R, hR, er⟩ := exists_subset_card_eq (show r ≤ D.R.card by rw [D.cardR]; omega)
    obtain ⟨Z, hZ, ez⟩ := exists_subset_card_eq (hz.trans_eq D.cardZ.symm)
    obtain ⟨j, hj, hjr⟩ := exists_mem_notMem_of_card_lt_card
      (show R.card < D.R.card by rw [er, D.cardR]; omega)
    obtain ⟨i, hi, hi'⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert j R).card < D.R.card by rw [card_insert_of_notMem hjr, er, D.cardR]; omega)
    obtain ⟨hij, hir⟩ := not_or.mp (mt mem_insert.mpr hi')
    have hiz := mt (@hZ i) (disjoint_left.mp D.apart hi)
    have hjz := mt (@hZ j) (disjoint_left.mp D.apart hj)
    have h := two_inserts G D hN hb t u hm' (union_subset_union hR hZ)
      (show i ∉ R ∪ Z by simp [hir,hiz]) (show j ∉ R ∪ Z by simp [hjr,hjz]) hij
    simp only [← insert_union, hf _ (insert_subset hi (insert_subset hj hR)) _ hZ,
      hf _ (insert_subset hj hR) _ hZ, hf _ (insert_subset hi hR) _ hZ, hf _ hR _ hZ,
      card_insert_of_notMem hi', card_insert_of_notMem hjr, card_insert_of_notMem hir,
      er, ez] at h
    rw [show f (r+2) z - 2*f (r+1) z + f r z =
      (f (r+2) z - f (r+1) z) - (f (r+1) z - f r z) by ring]
    refine h.trans ?_
    calc
      _ ≤ 4 * (budget G / m * (budget G / m) * scale G) := by
        have := cost_nn G D j
        gcongr
        · exact cost_special G D i hi
        · exact cost_special G D j hj
      _ = 4 * budget G ^ 2 * scale G / (m:ℝ)^2 := by ring
      _ ≤ K / (m:ℝ)^2 := div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity))
        (by positivity)

end ProphetSeparation.WidthBarrier

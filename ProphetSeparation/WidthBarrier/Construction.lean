module

public import ProphetSeparation.WidthBarrier.MaximumLaw
public import ProphetSeparation.WidthBarrier.BaseGame
public import ProphetSeparation.WidthBarrier.Observations
import ProphetSeparation.Dyadic
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Tactic.Linarith

/-!
# Special and background labels

Use one sure offer and two populations of independent Poisson maxima.
A rare upgrade at a background label supplies the running reward. Each
upgraded draw replaces the original value, even if it was positive.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open MeasureTheory Finset
variable {n m N : ℕ}

/-- The locations of the sure price and both populations. -/
structure Pools (n m N : ℕ) where
  s : Fin n
  R : Finset (Fin n)
  Z : Finset (Fin n)
  cardR : R.card = m
  cardZ : Z.card = N
  apart : Disjoint R Z
  cover : R ∪ Z = univ.erase s

/-- Independently replace a sample by b with probability p. -/
def upgrade (μ : Measure ℝ) (p b : ℝ) :=
  ENNReal.ofReal (1-p) • μ + ENNReal.ofReal p • Measure.dirac b

variable (G : BaseGame)

def specialIntensity (m : ℕ) :=
  ENNReal.ofReal (G.slice.mass / m) • G.slice.ν

def residualIntensity :=
  G.g.Λ - ENNReal.ofReal G.slice.mass • G.slice.ν

def backgroundIntensity (N : ℕ) :=
  ENNReal.ofReal (1 / (N:ℝ)) • residualIntensity G

def prize (N : ℕ) := N * G.g.d

def prizeChance (N : ℕ) : ℝ := (1 / (N:ℝ))^2


theorem prizeChance_mem (hN : 0 < N) : prizeChance N ∈ Set.Icc (0:ℝ) 1 := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  exact ⟨sq_nonneg _, pow_le_one₀ (by positivity) (div_le_one_of_le₀ hn (by positivity))⟩

theorem upgrade_prob {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (b : ℝ) : IsProbabilityMeasure (upgrade μ p b) := by
  constructor
  simp [upgrade, ← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1]

theorem upgrade_ae {μ : Measure ℝ} {p b : ℝ} {q : ℝ → Prop}
    (h : ∀ᵐ x ∂μ, q x) (hb : q b) : ∀ᵐ x ∂upgrade μ p b, q x :=
  ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure h _,
    Measure.ae_smul_measure (by simpa using hb : ∀ᵐ x ∂Measure.dirac b, q x) _⟩

theorem upgrade_ordinary {μ : Measure ℝ} [IsFiniteMeasure μ] {p : ℝ} (hp : 0 ≤ p) (b : ℝ) :
    (upgrade μ p b).real (Set.Ioo 0 b) ≤ μ.real (Set.Ioi 0) := by
  unfold Measure.real
  simp only [upgrade, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioo,
    Set.indicator_of_notMem (by simp : b ∉ Set.Ioo 0 b), mul_zero, add_zero, ENNReal.toReal_mul]
  refine mul_le_of_le_one_left ENNReal.toReal_nonneg ?_ |>.trans ?_
  · exact (ENNReal.toReal_le_of_le_ofReal zero_le_one)
      (ENNReal.ofReal_le_ofReal (sub_le_self _ hp))
  exact measureReal_mono Set.Ioo_subset_Ioi_self

instance : IsFiniteMeasure (residualIntensity G) :=
  isFiniteMeasure_of_le _ Measure.sub_le

theorem intensity_split :
    residualIntensity G + ENNReal.ofReal G.slice.mass • G.slice.ν = G.g.Λ := by
  have : IsFiniteMeasure (ENNReal.ofReal G.slice.mass • G.slice.ν) :=
    isFiniteMeasure_of_le _ G.slice.dominated
  exact Measure.sub_add_cancel_of_le G.slice.dominated

variable (D : Pools n m N)

/-- Ordinary intensity at a non-sure label. -/
def intensity (i : Fin n) :=
  if i ∈ D.R then specialIntensity G m else backgroundIntensity G N

theorem intensity_ac (i : Fin n) : intensity G D i ≪ G.g.Λ := by
  have h : residualIntensity G ≪ G.g.Λ := Measure.absolutelyContinuous_of_le Measure.sub_le
  intro E he
  by_cases hi : i ∈ D.R
  · simp [intensity, hi, specialIntensity, G.slice.absolutelyContinuous he]
  simp [intensity, hi, backgroundIntensity, h he]

instance (i : Fin n) : IsFiniteMeasure (intensity G D i) := by
  unfold intensity specialIntensity backgroundIntensity
  split <;> constructor <;> rw [smul_apply, smul_eq_mul] <;> finiteness

theorem intensity_positive (i : Fin n) : ∀ᵐ x ∂intensity G D i, 0 < x :=
  (intensity_ac G D i).ae_le G.g.positive

instance (i : Fin n) : NoAtoms (intensity G D i) := by
  let := G.atomless
  let := singleton_null G.g.Λ
  have : NullSingletonClass (intensity G D i) :=
    ⟨fun x ↦ intensity_ac G D i (measure_singleton x)⟩
  exact atomless_of_positive _ (intensity_positive G D i)

instance (i : Fin n) : IsProbabilityMeasure (maximumLaw (intensity G D i)) :=
  maximumLaw_prob _ (intensity_positive G D i)

/-- Actual offer law. Only the background population gets upgrades. -/
def offerLaw (i : Fin n) :=
  if i = D.s then Measure.dirac G.g.a else
    if i ∈ D.R then maximumLaw (intensity G D i)
    else upgrade (maximumLaw (intensity G D i)) (prizeChance N) (prize G N)

theorem offerLaw_prob (hN : 0 < N) (i : Fin n) : IsProbabilityMeasure (offerLaw G D i) := by
  unfold offerLaw
  split_ifs
  · infer_instance
  · infer_instance
  exact upgrade_prob (prizeChance_mem hN) _

theorem cap_nonneg : 0 ≤ G.cap := G.g.price.trans G.sure_le

/-- The support consists of ordinary offers in the bounded interval and
the one prize amount. -/
theorem offerLaw_support (i : Fin n) :
    ∀ᵐ x ∂offerLaw G D i, x ∈ Set.Icc 0 G.cap ∨ x = prize G N := by
  have h : ∀ᵐ x ∂maximumLaw (intensity G D i), x ∈ Set.Icc 0 G.cap ∨ x = prize G N := by
    refine maximumLaw_ae _ (Or.inl ⟨le_rfl,cap_nonneg G⟩) ?_
    filter_upwards [intensity_positive G D i,(intensity_ac G D i).ae_le G.marks_le] with x hx hx'
    exact Or.inl ⟨hx.le,hx'⟩
  unfold offerLaw
  split_ifs
  · simpa using (Or.inl ⟨G.g.price,G.sure_le⟩ :
      G.g.a ∈ Set.Icc 0 G.cap ∨ G.g.a = prize G N)
  · exact h
  exact upgrade_ae h (Or.inr rfl)

theorem offerLaw_range (hb : G.cap < prize G N) (i : Fin n) :
    ∀ᵐ x ∂offerLaw G D i, x ∈ Set.Icc 0 (prize G N) := by
  filter_upwards [offerLaw_support G D i] with x hx
  rcases hx with h|rfl
  · exact ⟨h.1,h.2.trans hb.le⟩
  exact ⟨(cap_nonneg G).trans hb.le,le_rfl⟩

theorem offerLaw_finite (hN : 0 < N) (hb : G.cap < prize G N) :
    Integrable best (Measure.pi (offerLaw G D)) := by
  have := offerLaw_prob G D hN
  refine Integrable.of_bound General.best_continuous.aestronglyMeasurable (prize G N) ?_
  filter_upwards [ae_all_iff.mpr fun i ↦ (measurePreserving_eval (offerLaw G D) i)
    |>.quasiMeasurePreserving.ae (offerLaw_range G D hb i)] with x hx
  rw [Real.norm_of_nonneg (General.best_nonneg (fun i ↦ (hx i).1))]
  unfold best
  split
  · exact Finset.sup'_le _ _ fun i _ ↦ (hx i).2
  exact (cap_nonneg G).trans hb.le

/-- The unrounded three-law instance. The strict prize separation is
explicit throughout the construction. -/
def unrounded (hN : 0 < N) (hb : G.cap < prize G N) : General.Instance n :=
  ⟨offerLaw G D, offerLaw_prob G D hN,
    fun i ↦ (offerLaw_range G D hb i).mono fun _ hx ↦ hx.1, offerLaw_finite G D hN hb⟩

theorem Pools.special_ne {i : Fin n} (h : i ∈ D.R) : i ≠ D.s :=
  (mem_erase.mp (D.cover ▸ mem_union_left D.Z h : i ∈ univ.erase D.s)).1

theorem Pools.background_ne {i : Fin n} (h : i ∈ D.Z) : i ≠ D.s :=
  (mem_erase.mp (D.cover ▸ mem_union_right D.R h : i ∈ univ.erase D.s)).1

theorem unrounded_populations (hm : 0 < m) (hN : 0 < N) (hb : G.cap < prize G N) :
    Populations (unrounded G D hN hb) D.s m N := by
  refine ⟨⟨G.g.a,G.g.price,by simp [unrounded,offerLaw]⟩,hm,hN,D.R,D.Z,
    D.cardR,D.cardZ,D.apart,D.cover,?_,?_⟩
  · intro i hi j hj
    simp [unrounded, offerLaw, D.special_ne hi, D.special_ne hj, intensity, hi, hj]
  intro i hi j hj
  simp [unrounded, offerLaw, D.background_ne hi, D.background_ne hj, intensity,
    disjoint_right.mp D.apart hi, disjoint_right.mp D.apart hj]

theorem ordinary_intensity (i : Fin n) (hi : i ≠ D.s) :
    (offerLaw G D i).real (Set.Ioo 0 (prize G N)) ≤
      1 - Real.exp (-(intensity G D i).real Set.univ) := by
  rw [← maximumLaw_positive_mass _ (intensity_positive G D i), offerLaw, ite_eq_right hi]
  split
  · exact measureReal_mono Set.Ioo_subset_Ioi_self
  exact upgrade_ordinary (sq_nonneg _) _

theorem total_intensity_on (E : Set ℝ) (hm : 0 < m) (hN : 0 < N) :
    ∑ i ∈ univ.erase D.s, (intensity G D i).real E = G.g.Λ.real E := by
  rw [← D.cover, sum_union D.apart]
  have hr : ∀ i ∈ D.R, (intensity G D i).real E = (G.slice.mass / m) * G.slice.ν.real E := by
    intro i hi
    simp [intensity, hi, specialIntensity, Measure.real, ENNReal.toReal_ofReal
      (div_nonneg G.slice.mass_pos.le (Nat.cast_nonneg m))]
  have hz : ∀ i ∈ D.Z, (intensity G D i).real E =
      (1 / (N:ℝ)) * (residualIntensity G).real E := by
    intro i hi
    simp [intensity, disjoint_right.mp D.apart hi, backgroundIntensity, Measure.real]
  rw [sum_congr rfl hr, sum_congr rfl hz, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    D.cardR, D.cardZ, ← mul_assoc, mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),
    ← mul_assoc (N:ℝ), mul_one_div_cancel (by positivity : (N:ℝ) ≠ 0), one_mul]
  have := isFiniteMeasure_of_le _ G.slice.dominated
  rw [← intensity_split G, measureReal_add_apply, add_comm]
  simp [Measure.real, ENNReal.toReal_ofReal G.slice.mass_pos.le]


theorem total_intensity (hm : 0 < m) (hN : 0 < N) :
    ∑ i ∈ univ.erase D.s, (intensity G D i).real Set.univ = G.g.rate :=
  total_intensity_on G D Set.univ hm hN

/-- The two curves as functions of remaining time. -/
def curve (u : Bool) : ℝ → ℝ := if u then G.g.Y else G.g.X

theorem curve_slope (u) : lowerSlope (curve G u) G.slope := by
  cases u
  · exact G.alone_slope
  exact G.pending_slope

theorem curve_measurable (u) : Measurable (curve G u) := by
  cases u
  · exact X_meas G.g
  exact Y_meas G.g

/-- The reference rule ignores rank and all past values. For a current
sure offer use the continuation after deleting that offer. -/
def reference : TimedPolicy n := fun h j t x ↦
  if x = prize G N then true else if x = 0 then false else
    decide (curve G (decide (j ≠ D.s ∧ D.s ∉ h.map Prod.fst)) (1-t) < x)

theorem reference_borel : TimedBorel (reference G D) := by
  intro l i
  let u := decide (i ≠ D.s ∧ D.s ∉ l)
  have hx : Measurable fun z : Sample n ↦ z.2 i := (measurable_pi_apply i).comp measurable_snd
  have ht : Measurable fun z : Sample n ↦ 1 - z.1 i :=
    measurable_const.sub ((measurable_pi_apply i).comp measurable_fst)
  have he : ∀ z : Sample n, reference G D (l.map fun a ↦ (a,z.1 a,z.2 a)) i (z.1 i) (z.2 i) =
      true ↔ z.2 i = prize G N ∨ (z.2 i ≠ 0 ∧ curve G u (1-z.1 i) < z.2 i) := by
    intro z
    simp [reference, List.map_map, Function.comp_def, u]
  simp_rw [he]
  exact (measurableSet_eq_fun hx measurable_const).union
    ((measurableSet_eq_fun hx measurable_const).compl.inter
      (measurableSet_lt ((curve_measurable G u).comp ht) hx))

theorem reference_zero (hb : G.cap < prize G N) (h j t) : reference G D h j t 0 = false := by
  simp [reference, (lt_of_le_of_lt (cap_nonneg G) hb).ne]

theorem reference_prize (h j t) : reference G D h j t (prize G N) = true := by
  simp [reference]

theorem reference_ordinary (I : General.Instance n) (j : Fin n) (t : ℝ)
    {v : ℝ} (hv : v ∈ Set.Ioo 0 (prize G N)) :
    ∀ᵐ z ∂sampleLaw I, reference G D
      (history t (observeAt j t v z).2 (observeAt j t v z).1) j t v =
      decide (curve G (surePending D.s j t z) (1-t) < v) := by
  have : NullSingletonClass dateLaw := by unfold dateLaw; infer_instance
  have hs : ∀ᵐ x ∂dates n, x D.s ≠ t :=
    (measurePreserving_eval (fun _ : Fin n ↦ dateLaw) D.s).quasiMeasurePreserving.ae
      (dateLaw.ae_ne t)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs] with z hz
  have he : D.s ∈ List.ofFn (Tuple.sort (observeAt j t v z).1) :=
    (List.mem_ofFn' _ _).mpr ((Tuple.sort _).surjective _)
  have ht : t ≤ z.1 D.s ↔ t < z.1 D.s := ⟨fun h ↦ h.lt_of_ne hz.symm, le_of_lt⟩
  have he' : D.s ∈ prior t (observeAt j t v z).1 ↔ (observeAt j t v z).1 D.s < t := by
    simp [prior, he]
  by_cases hj : j = D.s
  · simp [reference, surePending, hv.2.ne, hv.1.ne', hj]
  simp [reference, surePending, hv.2.ne, hv.1.ne', hj, history, List.map_map, Function.comp_def,
    he']
  simp [observeAt, Ne.symm hj, ht]

/-- The performance bound for the concrete reference policy. The remaining
local estimates concern only a threshold disagreement and the continuation
after rejection, for almost every planted mark and date. -/
theorem construction_strips (hm : 0 < m) (hN : 0 < N) (hb : G.cap < prize G N)
    {k S : ℕ} (C : Controller n k S) {ρ A B : ℝ} (hρ : 0 < ρ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ j, ∀ᵐ v ∂(offerLaw G D j).restrict (Set.Ioo 0 (prize G N)), ∀ u, ∀ᵐ t ∂dateLaw,
      let x := curve G u (1-t)
      let T := statusTest C (some D.s) j D.s t v u (decide (x < v))
      let I := unrounded G D hN hb
      let F := continuation (reference G D) I j
      let a := ∫ z, gain v x (F (observeAt j t v z)) (T z) ∂sampleLaw I
      a ≤ A ∧ (0 < |v-x| → a ≤ B / |v-x|^3)) :
    let I := unrounded G D hN hb
    C.reward I (some D.s) - timedReward I (reference G D) ≤
      (1 + G.g.rate) * (2 * ((2*ρ/G.slope)*A + 8*B/(G.slope*ρ^2))) := by
  let I := unrounded G D hN hb
  rw [← total_intensity G D hm hN]
  refine ordinary_strips I C (some D.s) (reference G D) (reference_borel G D) D.s
    ((cap_nonneg G).trans hb.le) (fun i ↦ (offerLaw_range G D hb i).mono fun _ hx ↦ hx.2)
    (reference_zero G D hb) (reference_prize G D) _ (ordinary_intensity G D) G.slope_pos
    (curve_slope G) (curve_measurable G) hρ hA hB ?_
  intro j
  filter_upwards [ae_restrict_mem measurableSet_Ioo,h j] with v hv hv'
  intro u
  filter_upwards [hv' u] with t ht
  have he := byStatus_gain I C (some D.s) j D.s t v u (reference G D) (curve G u (1-t))
    ((reference_ordinary G D I j t hv).mono fun z hz hu ↦ by rw [hz,hu])
  simpa only [he] using ht

theorem pools_exist (hn : n = 1 + m + N) : Nonempty (Pools n m N) := by
  let s : Fin n := ⟨0,by omega⟩
  let A := univ.erase s
  have ha : A.card = m + N := by simp [A, hn]; omega
  obtain ⟨R,hR,h⟩ := exists_subset_card_eq (s := A) (n := m) (by omega)
  refine ⟨⟨s,R,A \ R,h,?_,disjoint_left.mpr fun _ hi hj ↦ (mem_sdiff.mp hj).2 hi,?_⟩⟩
  · rw [card_sdiff_of_subset hR,ha]; omega
  exact union_sdiff_of_subset hR

end ProphetSeparation.WidthBarrier

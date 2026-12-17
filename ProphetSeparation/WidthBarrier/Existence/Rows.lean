module

public import ProphetSeparation.WidthBarrier.Existence.Geometry
public import ProphetSeparation.WidthBarrier.Existence.Survival
public import ProphetSeparation.SignCert.Rows
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional moments below the lowest stream price

The clock starts when a mark at the lowest stream price first qualifies.
Its exponential moments are evaluated by integration by parts. While the
sure offer is pending we average over its possible dates before replacing
the continuation price.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier
open Real Set MeasureTheory intervalIntegral
open SignCert (E F M D v len q b₀ cont_E cont_M deriv_M F_add)

variable {g : RunningGame} {A B P x h : ℝ}
attribute [local fun_prop] cont_E cont_M

private theorem moment_tail (P l : ℝ) (j : ℕ) :
    (∫ y in (0:ℝ)..l, y^j * (F P l - F P y)) = M P (j+1) l / (j+1:ℝ) := by
  let f := fun y ↦ y^(j+1) * (F P l - F P y) + M P (j+1) y
  let r := fun y ↦ y^j * (F P l - F P y)
  have i : Continuous r := by unfold r SignCert.F; fun_prop
  have d (y : ℝ) : HasDerivAt f ((j+1:ℝ)*r y) y := by
    convert ((hasDerivAt_pow (j+1) y).mul
      ((deriv_M P y 0).const_sub (F P l))).add (deriv_M P y (j+1)) using 1
    · rfl
    simp only [r, F, pow_zero, one_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring
  have e := integral_eq_sub_of_hasDerivAt (a := 0) (b := l)
    (f' := fun y ↦ (j+1:ℝ)*r y) (fun y _ ↦ d y)
    ((continuous_const.mul i).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at e
  rw [eq_div_iff (by positivity : (j+1:ℝ) ≠ 0), mul_comm]
  simpa [f, r, M] using e

private def predicted (P l b r y : ℝ) := b + r * F P (l-y)

private def pay (P l b r c d : ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  f y * E P y * (c - d * predicted P l b r y)

private lemma pay_cont (P l b r c d : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (pay P l b r c d f) := by
  unfold pay predicted SignCert.F
  fun_prop

private lemma pay_power (hp : 0 < P) (l b r c d : ℝ) (j : ℕ) :
    (∫ y in (0:ℝ)..l, pay P l b r c d (fun y ↦ y^j) y) =
    (c-d*b) * M P j l - d*r * (M P (j+1) l / (j+1:ℝ)) := by
  let a := fun y ↦ y^j * E P y
  let u := fun y ↦ y^j * (F P l - F P y)
  have eq (y : ℝ) : pay P l b r c d (fun y ↦ y^j) y = (c-d*b)*a y - d*r*u y := by
    have e := F_add P y hp (l-y)
    rw [add_sub_cancel] at e
    dsimp only [pay, predicted, a, u]
    rw [e]
    ring
  have ia : Continuous a := by unfold a; fun_prop
  have iu : Continuous u := by unfold u SignCert.F; fun_prop
  simp_rw [eq]
  rw [intervalIntegral.integral_sub ((ia.intervalIntegrable _ _).const_mul _)
    ((iu.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← moment_tail]
  rfl

private lemma pay_one (hp : 0 < P) (l b r c d : ℝ) :
    (∫ y in (0:ℝ)..l, pay P l b r c d (fun _ ↦ 1) y) =
    (c-d*b) * M P 0 l - d*r * M P 1 l := by
  simpa using pay_power hp l b r c d 0

private lemma pay_center (hp : 0 < P) (l b r c : ℝ) :
    (∫ y in (0:ℝ)..l, pay P l b r c 1 (fun y ↦ y - 1/2) y) =
    (c-b) * (M P 1 l - M P 0 l / 2) + r * (M P 1 l - M P 2 l) / 2 := by
  have eq (y : ℝ) : pay P l b r c 1 (fun y ↦ y - 1/2) y =
      pay P l b r c 1 (fun z ↦ z^1) y - pay P l b r c 1 (fun _ ↦ 1) y / 2 := by
    unfold pay
    ring
  simp_rw [eq]
  rw [intervalIntegral.integral_sub
    ((pay_cont P l b r c 1 (by fun_prop)).intervalIntegrable _ _)
    (((pay_cont P l b r c 1 continuous_const).intervalIntegrable _ _).div_const _),
    intervalIntegral.integral_div, pay_power hp, pay_one hp]
  norm_num
  ring

-- Error of the continuation substitution on the pending triangle.
-- Outside this triangle the continuation can be replaced pointwise.
private def extra (P A x : ℝ) := F P (max (A-x) 0)

private lemma extra_cont (P A : ℝ) : Continuous (extra P A) := by
  unfold extra SignCert.F
  fun_prop

private lemma extra_eq (P A x : ℝ) :
    extra P A x = {t | t ≤ A}.indicator (fun t ↦ F P (A-t)) x := by
  by_cases e : x ≤ A
  · simp [extra, indicator, e]
  simp [extra, max_eq_right (sub_nonpos.mpr (not_le.mp e).le), indicator, e, F, M]

private lemma extra_sum (P : ℝ) (ha : 0 ≤ A) (hh : 0 ≤ h) :
    (∫ x in (0:ℝ)..h, extra P A x) = ∫ x in (0:ℝ)..min A h, F P (A-x) := by
  rcases le_total A h with e | e
  · simp_rw [extra_eq, min_eq_left e]
    exact intervalIntegral.integral_indicator ⟨ha,e⟩
  rw [min_eq_right e]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hh] at hx
  simp [extra, max_eq_left (sub_nonneg.mpr (hx.2.trans e))]

private def residual (g : RunningGame) (A B : ℝ) (f : ℝ → ℝ) (x h : ℝ) :=
  f (B-h) * E g.rate (B-h) *
    (F g.rate h + E g.rate h * extra g.rate A x - g.Y h)

private def correction (g : RunningGame) (A B : ℝ) (f : ℝ → ℝ) (x h : ℝ) :=
  if x ≤ h ∧ h ≤ B then residual g A B f x h else 0

private lemma correct_slice (H : RowGeometry g A B) (f : ℝ → ℝ) (hh : h ∈ Icc (0:ℝ) 1) :
    (∫ x in (0:ℝ)..1, correction g A B f x h) = 0 := by
  by_cases hb : h ≤ B
  · have e (x : ℝ) : correction g A B f x h =
        {t | t ≤ h}.indicator (fun t ↦ residual g A B f t h) x := by
      simp [correction, indicator, hb]
    simp_rw [e]
    rw [intervalIntegral.integral_indicator hh]
    unfold residual
    have i := (extra_cont g.rate A).intervalIntegrable (μ := volume) 0 h
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (intervalIntegrable_const.add (i.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_add intervalIntegrable_const (i.const_mul _),
      intervalIntegral.integral_const_mul, extra_sum _ H.domain.sure.1.le hh.1,
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, smul_eq_mul, H.pending _ ⟨hh.1,hb⟩]
    ring
  simp [correction, hb]

private abbrev unitTime : Measure ℝ := volume.restrict (Ioc 0 1)

private lemma residual_cont (g : RunningGame) (A B : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (Function.uncurry (residual g A B f)) (Icc 0 1 ×ˢ Icc 0 1) := by
  have hy : ContinuousOn (fun z : ℝ × ℝ ↦ g.Y z.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    g.Y_continuous.comp continuous_snd.continuousOn fun _ h ↦ h.2
  unfold Function.uncurry residual SignCert.F
  have he := extra_cont g.rate A
  exact ((hf.comp (continuous_const.sub continuous_snd)).mul
    ((cont_E _).comp (continuous_const.sub continuous_snd))).continuousOn.mul
    ((((cont_M _ _).comp continuous_snd).add
      (((cont_E _).comp continuous_snd).mul (he.comp continuous_fst))).continuousOn.sub hy)

private lemma correction_prod (g : RunningGame) (A B : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (Function.uncurry (correction g A B f)) (unitTime.prod unitTime) := by
  have i : Integrable (Function.uncurry (residual g A B f)) (unitTime.prod unitTime) := by
    rw [unitTime, Measure.prod_restrict]
    exact ((residual_cont g A B hf).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self
        Ioc_subset_Icc_self)
  convert i.indicator ((measurableSet_le measurable_fst measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_const (a := B)))) using 1
  funext z
  simp [Function.uncurry, correction, indicator]

private lemma correction_int (g : RunningGame) (A B : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (hx : x ∈ Icc (0:ℝ) 1) : IntervalIntegrable (correction g A B f x) volume 0 1 := by
  have cont : ContinuousOn (residual g A B f x) (Icc 0 1) :=
    (residual_cont g A B hf).comp (continuous_const.prodMk continuous_id').continuousOn
      fun _ h ↦ ⟨hx,h⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  change Integrable (correction g A B f x) unitTime
  have i : Integrable (residual g A B f x) unitTime :=
    (cont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  convert i.indicator
    ((measurableSet_le (measurable_const (a := x)) measurable_id).inter
      (measurableSet_le measurable_id (measurable_const (a := B)))) using 1
  funext t
  simp [correction, indicator]

private def adjust (g : RunningGame) (A B : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ h in (0:ℝ)..1, correction g A B f x h

private lemma adjust_int (g : RunningGame) (A B : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (adjust g A B f) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  unfold adjust
  simp_rw [integral_of_le zero_le_one]
  exact (correction_prod g A B hf).integral_prod_left

private lemma cancel (H : RowGeometry g A B) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in (0:ℝ)..1, adjust g A B f x) = 0 := by
  unfold adjust
  simp_rw [integral_of_le zero_le_one]
  rw [integral_integral_swap (correction_prod g A B hf)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro h hh
  rw [← integral_of_le zero_le_one]
  exact correct_slice H f (Ioc_subset_Icc_self hh)

private def hazard (g : RunningGame) (f : ℝ → ℝ) (t : ℝ) := g.Λ.real (Ioi (f t))

private lemma haz_int (g : RunningGame) {f : ℝ → ℝ} (hf : Measurable f) (l u : ℝ) :
    IntervalIntegrable (hazard g f) volume l u := by
  have hm : Measurable (fun c ↦ g.Λ.real (Ioi c)) :=
    Antitone.measurable fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)
  rw [intervalIntegrable_iff]
  apply IntegrableOn.of_bound measure_Ioc_lt_top (hm.comp hf).aestronglyMeasurable g.rate
  refine ae_of_all _ fun y ↦ ?_
  rw [Function.comp_apply, Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono (subset_univ _)

private lemma haz_bounds (g : RunningGame) {f : ℝ → ℝ} (hf : Measurable f)
    {l u : ℝ} (h : l ≤ u) :
    (∫ t in l..u, hazard g f t) ∈ Icc 0 (g.rate * (u-l)) := by
  refine ⟨intervalIntegral.integral_nonneg h (fun _ _ ↦ measureReal_nonneg), ?_⟩
  have hb := intervalIntegral.integral_mono_on h (haz_int g hf l u)
    (intervalIntegrable_const (c := g.rate)) fun _ _ ↦ measureReal_mono (subset_univ _)
  simpa [mul_comm] using hb

/-- Survival at the start of the eligible interval relative to survival
at the pending crossing. For an empty interval use the sure date. -/
def rowWeight (g : RunningGame) (A B x : ℝ) :=
  exp ((∫ t in B..max x B, g.Λ.real (Ioi (g.Y t))) -
    ∫ t in D g.rate A B..max x (D g.rate A B), g.Λ.real (Ioi (g.X t)))

private lemma weight_eq (g : RunningGame) (A B x : ℝ) :
    rowWeight g A B x = exp ((∫ t in B..max x B, hazard g g.Y t) -
      ∫ t in D g.rate A B..max x (D g.rate A B), hazard g g.X t) := rfl

private theorem weight_cont (g : RunningGame) (A B : ℝ) :
    Continuous (rowWeight g A B) :=
  Real.continuous_exp.comp <|
    (((continuous_primitive (haz_int g (Y_meas g)) B).comp (continuous_id'.max continuous_const)).sub
    ((continuous_primitive (haz_int g (X_meas g)) (D g.rate A B)).comp
      (continuous_id'.max continuous_const)))

/-- All three pointwise bounds hold, including both crossing endpoints. -/
theorem RowGeometry.weight (H : RowGeometry g A B) :
    SignCert.Weight g.rate A B (rowWeight g A B) := by
  have bd := H.domain.B_le
  refine ⟨(weight_cont g A B).aemeasurable, ?_, ?_, ?_⟩
  · intro x hx
    simp [rowWeight, max_eq_right hx.2, max_eq_right (hx.2.trans bd)]
  · intro x hx
    rw [weight_eq, max_eq_left hx.1.le, max_eq_right hx.2, integral_same, sub_zero]
    exact ⟨one_le_exp_iff.mpr (haz_bounds g (Y_meas g) hx.1.le).1,
      exp_le_exp.mpr (haz_bounds g (Y_meas g) hx.1.le).2⟩
  intro x hx
  have dx := hx.1.le
  have bx := bd.trans dx
  have order : (∫ t in D g.rate A B..x, hazard g g.Y t) ≤
      ∫ t in D g.rate A B..x, hazard g g.X t := by
    apply intervalIntegral.integral_mono_on dx (haz_int g (Y_meas g) _ _)
      (haz_int g (X_meas g) _ _)
    intro t ht
    have h0 := H.domain.stream.1.le.trans (bd.trans ht.1)
    exact measureReal_mono (Ioi_subset_Ioi (H.order t ⟨h0,ht.2.trans hx.2⟩))
  rw [weight_eq, max_eq_left bx, max_eq_left dx]
  refine ⟨exp_le_exp.mpr ?_, exp_le_exp.mpr ?_⟩
  · linarith only [(haz_bounds g (Y_meas g) bx).1, (haz_bounds g (X_meas g) dx).2]
  rw [← integral_add_adjacent_intervals (haz_int g (Y_meas g) B (D g.rate A B))
    (haz_int g (Y_meas g) _ x)]
  linarith only [order, (haz_bounds g (Y_meas g) bd).2]

-- Remaining time decreases from entry to finish. These coincide when
-- the sure offer is accepted before any stream price below v is used.
private def entry (P A B x : ℝ) := min (D P A B) (max x B)
private def finish (A x : ℝ) := if x ≤ A then x else 0

private lemma entry_le (H : RowGeometry g A B) (x : ℝ) :
    entry g.rate A B x ≤ 1 :=
  (min_le_left _ _).trans H.domain.horizon.2

private lemma B_entry (H : RowGeometry g A B) (x : ℝ) :
    B ≤ entry g.rate A B x :=
  le_min H.domain.B_le (le_max_right ..)

private lemma at_sure (H : RowGeometry g A B) (hx : x ≤ A) :
    entry g.rate A B x = max x B := by
  rw [entry, min_eq_right ((max_le_max hx (le_refl B)).trans H.domain.horizon.1)]

private lemma bounds (H : RowGeometry g A B) (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ finish A x ∧ finish A x ≤ entry g.rate A B x ∧
    entry g.rate A B x - finish A x = len g.rate A B x := by
  by_cases e : x ≤ A
  · rw [finish, ite_eq_left e, at_sure H e, len, ite_eq_left e]
    exact ⟨hx.1, le_max_left .., by rw [← max_sub_sub_right, sub_self, max_comm]⟩
  rw [finish, ite_eq_right e, len, ite_eq_right e, sub_zero]
  exact ⟨le_rfl, H.domain.stream.1.le.trans (B_entry H x), rfl⟩

private lemma hazard_full (H : RowGeometry g A B) {f : ℝ → ℝ} {t : ℝ}
    (ht : f t < v g.rate A B) : hazard g f t = g.rate := by
  apply measureReal_congr
  filter_upwards [H.marks] with c hc
  exact ⟨fun _ ↦ mem_univ _, fun _ ↦ ht.trans hc⟩

private lemma flat_path (H : RowGeometry g A B) {f : ℝ → ℝ} (hf : Measurable f)
    {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (h : ∀ t ∈ Ioo a b, f t < v g.rate A B) :
    pathSurvival g f a u = pathSurvival g f b u * E g.rate (b-a) := by
  have hc : (∫ t in a..b, hazard g f t) = g.rate * (b-a) := by
    rw [integral_congr_Ioo_of_le hab (g := fun _ ↦ g.rate)
      (fun t ht ↦ hazard_full H (h t ht)), intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  unfold pathSurvival E
  rw [← exp_add]
  congr 1
  have e := integral_add_adjacent_intervals (haz_int g hf a b) (haz_int g hf b u)
  rw [hc] at e
  unfold hazard at e
  linarith

private lemma pending_flat (H : RowGeometry g A B) (ha : 0 ≤ x) (hx : x ≤ B) :
    pathSurvival g g.Y x 1 = pathSurvival g g.Y B 1 * E g.rate (B-x) := by
  refine flat_path H (Y_meas g) hx _ fun t ht ↦ ?_
  exact (H.crossY t ⟨ha.trans ht.1.le,ht.2.trans_le H.domain.stream.2⟩).mpr ht.2

private lemma alone_flat (H : RowGeometry g A B) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ D g.rate A B) (u : ℝ) :
    pathSurvival g g.X a u = pathSurvival g g.X b u * E g.rate (b-a) := by
  refine flat_path H (X_meas g) hab _ fun t ht ↦ ?_
  exact (H.crossX t ⟨ha.trans ht.1.le,ht.2.trans_le (hb.trans H.domain.horizon.2)⟩).mpr
    (ht.2.trans_le hb)

private lemma early (H : RowGeometry g A B) (hx : x ≤ B) :
    entry g.rate A B x = B := by
  rw [entry, max_eq_right hx, min_eq_right H.domain.B_le]

private lemma start_late (g : RunningGame) (A : ℝ) (hx : B ≤ x) :
    pathSurvival g g.Y B 1 * rowWeight g A B x =
      pathSurvival g g.Y x 1 * pathSurvival g g.X (entry g.rate A B x) x := by
  have e : (∫ t in D g.rate A B..max x (D g.rate A B), hazard g g.X t) =
      ∫ t in entry g.rate A B x..x, hazard g g.X t := by
    rw [entry, max_eq_left hx]
    rcases le_total x (D g.rate A B) with h | h
    · simp [max_eq_right h, min_eq_right h]
    rw [max_eq_left h, min_eq_left h]
  rw [weight_eq, max_eq_left hx, e]
  unfold hazard pathSurvival
  rw [← exp_add, ← exp_add]
  congr 1
  have a := integral_add_adjacent_intervals (haz_int g (Y_meas g) B x)
    (haz_int g (Y_meas g) x 1)
  unfold hazard at a
  linarith

private lemma sure_surv (H : RowGeometry g A B) (hx : x ∈ Icc (0:ℝ) A) :
    survives g (1-x) (1-x) =
      pathSurvival g g.Y B 1 * rowWeight g A B x * E g.rate (len g.rate A B x) := by
  rw [survives_pending g ⟨hx.1,hx.2.trans H.domain.sure_le⟩ le_rfl, len, ite_eq_left hx.2]
  rcases le_total x B with h | h
  · rw [pending_flat H hx.1 h, H.weight.initial x ⟨hx.1,h⟩, mul_one,
      max_eq_left (sub_nonneg.mpr h)]
  rw [start_late g A h, at_sure H hx.2, max_eq_left h, max_eq_right (sub_nonpos.mpr h)]
  simp [pathSurvival, E]

private lemma in_window (H : RowGeometry g A B) (hx : x ∈ Icc (0:ℝ) 1)
    (hh : h ∈ Ioo (finish A x) (entry g.rate A B x)) :
    survives g (1-x) (1-h) = pathSurvival g g.Y B 1 * rowWeight g A B x *
      E g.rate (entry g.rate A B x - h) := by
  have h0 := (bounds H hx).1.trans hh.1.le
  rcases le_or_gt x h with e | e
  · have hb := (lt_max_iff.mp (hh.2.trans_le (min_le_right _ _))).resolve_left (not_lt.mpr e)
    have xb := e.trans hb.le
    rw [survives_pending g ⟨h0,hb.le.trans H.domain.stream.2⟩ e, pending_flat H h0 hb.le,
      H.weight.initial x ⟨hx.1,xb⟩, mul_one, early H xb]
  have xa : ¬ x ≤ A := fun hxa ↦ e.not_ge (by simpa [finish,hxa] using hh.1.le)
  rw [survives_rejected g hx ⟨h0,e.le⟩ (le_of_not_gt fun lt ↦ xa ((H.sure x hx).mp lt).le)]
  rcases le_total x B with xb | xb
  · rw [pending_flat H hx.1 xb, early H xb, H.weight.initial x ⟨hx.1,xb⟩, mul_one,
      alone_flat H h0 e.le (xb.trans H.domain.B_le), mul_assoc]
    simp only [pathSurvival, integral_same, neg_zero, exp_zero, one_mul, E]
    rw [← exp_add]
    ring_nf
  rw [start_late g A xb, alone_flat H h0 hh.2.le (min_le_left _ _), mul_assoc]

private lemma qualifies (H : RowGeometry g A B) (x : ℝ) (hh : h ∈ Ico (0:ℝ) 1) :
    threshold g (1-x) (1-h) < v g.rate A B ↔ h < entry g.rate A B x := by
  simp only [threshold, sub_sub_cancel, sub_le_sub_iff_left, entry, lt_min_iff, lt_max_iff]
  split
  next e =>
    rw [H.crossY h hh, or_iff_right (not_lt.mpr e)]
    exact ⟨fun hb ↦ ⟨hb.trans_le H.domain.B_le,hb⟩, And.right⟩
  next e => simp [H.crossX h hh, not_le.mp e]

private lemma clock (H : RowGeometry g A B) (x : ℝ) (h0 : 0 ≤ h)
    (he : h ≤ entry g.rate A B x) :
    exposure g (Measure.dirac (v g.rate A B)) (1-x) (1-h) = entry g.rate A B x - h := by
  let b := entry g.rate A B x
  have hu := entry_le H x
  have ht := he.trans hu
  unfold exposure
  simp_rw [integral_dirac]
  have e := integral_comp_sub_left (a := h) (b := 1)
    (fun t ↦ accept g (1-x) t (v g.rate A B)) 1
  rw [sub_self] at e
  rw [← e]
  calc
    _ = ∫ r in h..1, {u | u ≤ b}.indicator (fun _ ↦ (1:ℝ)) r := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne b, volume.ae_ne (1:ℝ)] with r rb r1 hr
      rw [uIoc_of_le ht] at hr
      have hr' : r ∈ Ico (0:ℝ) 1 := ⟨h0.trans hr.1.le,hr.2.lt_of_ne r1⟩
      simp only [accept, qualifies H _ hr', indicator, mem_ofPred_eq, le_iff_lt_or_eq, rb,
        or_false]
      rfl
    _ = _ := by
      rw [intervalIntegral.integral_indicator ⟨he,hu⟩, intervalIntegral.integral_const,
        smul_eq_mul, mul_one]

private lemma truncate_interval {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1)
    (f : ℝ → ℝ) (hz : ∀ t ∈ Ioo (0:ℝ) 1, t < l ∨ u < t → f t = 0) :
    (∫ t in (0:ℝ)..1, f t) = ∫ t in l..u, f t := by
  calc
    _ = ∫ t in (0:ℝ)..1, (Ioc l u).indicator f t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne l, volume.ae_ne (1:ℝ)] with t tl t1 ht
      rw [uIoc_of_le zero_le_one] at ht
      by_cases h : t ∈ Ioc l u
      · exact (indicator_of_mem h f).symm
      rw [indicator_of_notMem h]
      apply hz t ⟨ht.1,ht.2.lt_of_ne t1⟩
      simp only [mem_Ioc] at h
      grind
    _ = _ := by
      rw [integral_of_le zero_le_one, integral_of_le hlu, setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (Ioc_subset_Ioc hl hu)]

private lemma predict_pending (H : RowGeometry g A B) (hx : x ∈ Icc (0:ℝ) 1) (h : ℝ) :
    predicted g.rate (len g.rate A B x) (b₀ g.rate A x) (q g.rate A x)
      (entry g.rate A B x - h) = F g.rate h + E g.rate h * extra g.rate A x := by
  rw [predicted, ← (bounds H hx).2.2, sub_sub_sub_cancel_left]
  by_cases xa : x ≤ A
  · simp only [finish, b₀, q, xa, ite_true, extra, max_eq_left (sub_nonneg.mpr xa)]
    rw [← F_add _ _ H.domain.mass.1, ← F_add _ _ H.domain.mass.1, add_sub_left_comm]
  simp [finish, b₀, q, xa, extra, max_eq_right (sub_nonpos.mpr (not_le.mp xa).le), F, M]

private lemma prediction_error (H : RowGeometry g A B) (hx : x ∈ Icc (0:ℝ) 1)
    (hh : h ∈ Ioo (finish A x) (entry g.rate A B x)) (f : ℝ → ℝ) :
    let y := entry g.rate A B x - h
    rowWeight g A B x * (f y * E g.rate y) *
      (predicted g.rate (len g.rate A B x) (b₀ g.rate A x) (q g.rate A x) y -
        threshold g (1-x) (1-h)) = correction g A B f x h := by
  dsimp only
  simp only [threshold, sub_le_sub_iff_left, sub_sub_cancel, correction]
  rcases le_or_gt x h with e | e
  · have hb := (lt_max_iff.mp (hh.2.trans_le (min_le_right _ _))).resolve_left (not_lt.mpr e)
    have xb := e.trans hb.le
    rw [ite_eq_left e, ite_eq_left ⟨e,hb.le⟩, predict_pending H hx,
      H.weight.initial x ⟨hx.1,xb⟩, one_mul, early H xb]
    rfl
  have xa : ¬ x ≤ A := fun hxa ↦ e.not_ge (by simpa [finish,hxa] using hh.1.le)
  have ha := H.alone h ⟨(bounds H hx).1.trans hh.1.le,hh.2.le.trans (min_le_left _ _)⟩
  simp [not_le.mpr e, ha, predicted, ← (bounds H hx).2.2, finish, b₀, q, xa]

private def test (g : RunningGame) (A B c d : ℝ) (f : ℝ → ℝ) (s t : ℝ) :=
  survives g s t * accept g s t (v g.rate A B) *
    (f (exposure g (Measure.dirac (v g.rate A B)) s t) * (c-d*threshold g s t))

private lemma test_on (H : RowGeometry g A B) (hx : x ∈ Icc (0:ℝ) 1)
    (hh : h ∈ Ioo (finish A x) (entry g.rate A B x)) (c d : ℝ) (f : ℝ → ℝ) :
    test g A B c d f (1-x) (1-h) = pathSurvival g g.Y B 1 *
      (rowWeight g A B x * pay g.rate (len g.rate A B x) (b₀ g.rate A x) (q g.rate A x)
        c d f (entry g.rate A B x - h) + d * correction g A B f x h) := by
  have h0 := (bounds H hx).1.trans hh.1.le
  have ht := (qualifies H x ⟨h0,hh.2.trans_le (entry_le H x)⟩).mpr hh.2
  rw [test, accept, ite_eq_left ht, clock H x h0 hh.2.le, in_window H hx hh, pay,
    ← prediction_error H hx hh f]
  ring

private lemma test_off (H : RowGeometry g A B) (hx : x ∈ Icc (0:ℝ) 1) (hne : x ≠ A)
    (c d : ℝ) (f : ℝ → ℝ) (h : ℝ) (hh : h ∈ Ioo (0:ℝ) 1)
    (ho : h < finish A x ∨ entry g.rate A B x < h) :
    test g A B c d f (1-x) (1-h) = 0 := by
  rcases ho with ht | ht
  · by_cases xa : x ≤ A
    · rw [finish, ite_eq_left xa] at ht
      simp [test, survives_stopped g ht ((H.sure x hx).mpr (xa.lt_of_ne hne))]
    simp [finish, xa, not_lt.mpr hh.1.le] at ht
  simp [test, accept, qualifies H x ⟨hh.1.le,hh.2⟩, not_lt.mpr ht.le]

private lemma correction_off (H : RowGeometry g A B) (f : ℝ → ℝ)
    (h : ℝ) (hh : h ∈ Ioo (0:ℝ) 1) (ho : h < finish A x ∨ entry g.rate A B x < h) :
    correction g A B f x h = 0 := by
  rw [correction, ite_eq_right]
  intro e
  rcases ho with ht | ht
  · unfold finish at ht
    split at ht
    · exact (not_lt.mpr e.1) ht
    exact hh.1.asymm ht
  exact (not_lt.mpr (e.2.trans (B_entry H x))) ht

private lemma reverse_time (f : ℝ → ℝ) :
    (∫ t in (0:ℝ)..1, f t) = ∫ t in (0:ℝ)..1, f (1-t) := by
  rw [integral_comp_sub_left, sub_zero, sub_self]

private def moment (P A B c d : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ y in (0:ℝ)..len P A B x, pay P (len P A B x) (b₀ P A x) (q P A x) c d f y

-- The closed formula uses acceptance at x = A. Discard this single date
-- only for the outer integral, keeping the weight bounds everywhere.
private lemma conditional (H : RowGeometry g A B) (hx : x ∈ Icc (0:ℝ) 1)
    (hne : x ≠ A) (c d : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in (0:ℝ)..1, test g A B c d f (1-x) t) = pathSurvival g g.Y B 1 *
      (rowWeight g A B x * moment g.rate A B c d f x + d * adjust g A B f x) := by
  obtain ⟨hl,hle,elen⟩ := bounds H hx
  have he := entry_le H x
  let p := pay g.rate (len g.rate A B x) (b₀ g.rate A x) (q g.rate A x) c d f
  have ip : Continuous p := pay_cont _ _ _ _ _ _ hf
  have it : Continuous (fun h ↦ p (entry g.rate A B x - h)) := by fun_prop
  have ic := SignCert.subint (correction_int g A B hf hx) hl hle he
  rw [reverse_time, truncate_interval hl hle he _ (test_off H hx hne c d f),
    adjust, truncate_interval hl hle he _ (correction_off H f)]
  calc
    _ = ∫ h in finish A x..entry g.rate A B x, pathSurvival g g.Y B 1 *
        (rowWeight g A B x * p (entry g.rate A B x - h) + d * correction g A B f x h) :=
      integral_congr_Ioo_of_le hle fun _ hh ↦ test_on H hx hh c d f
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        ((it.intervalIntegrable _ _).const_mul _)
        (ic.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_comp_sub_left, sub_self, elen]
      rfl

private lemma transfer (H : RowGeometry g A B) (c d : ℝ) {f R : ℝ → ℝ} (hf : Continuous f)
    (hi : IntervalIntegrable R volume 0 1)
    (he : ∀ x, rowWeight g A B x * moment g.rate A B c d f x = R x) :
    (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, test g A B c d f s t) =
      pathSurvival g g.Y B 1 * ∫ x in (0:ℝ)..1, R x := by
  rw [reverse_time]
  calc
    _ = ∫ x in (0:ℝ)..1, pathSurvival g g.Y B 1 *
        (R x + d * adjust g A B f x) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne A] with x hne hx
      rw [uIoc_of_le zero_le_one] at hx
      rw [conditional H (Ioc_subset_Icc_self hx) hne c d hf, he]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi
        ((adjust_int g A B hf).const_mul d), intervalIntegral.integral_const_mul,
        cancel H hf, mul_zero, add_zero]

private def surePart (g : RunningGame) (A B : ℝ) :=
  {x | x ≤ A}.indicator (fun x ↦ rowWeight g A B x * E g.rate (max (B-x) 0))

private lemma sure_int (g : RunningGame) (A B : ℝ) :
    IntervalIntegrable (surePart g A B) volume 0 1 := by
  have h : Continuous (fun x ↦ rowWeight g A B x * E g.rate (max (B-x) 0)) :=
    (weight_cont g A B).mul ((cont_E _).comp (by fun_prop))
  rw [intervalIntegrable_iff]
  exact (intervalIntegrable_iff.mp (h.intervalIntegrable _ _)).indicator measurableSet_Iic

private lemma sure_total (H : RowGeometry g A B) :
    pathSurvival g g.Y B 1 * (∫ x in (0:ℝ)..1, surePart g A B x) =
      c_running * E g.rate 1 := by
  rw [← H.sure_eq, surePart, intervalIntegral.integral_indicator
    ⟨H.domain.sure.1.le,H.domain.sure_le⟩, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le H.domain.sure.1.le] at hx
  dsimp only
  rw [sure_surv H hx, len, ite_eq_left hx.2, mul_assoc]

private def massRow (g : RunningGame) (A B x : ℝ) :=
  rowWeight g A B x * M g.rate 0 (len g.rate A B x)

private lemma mass_eq (g : RunningGame) (A B : ℝ) :
    massRow g A B = fun x ↦ surePart g A B x - rowWeight g A B x * SignCert.c₁ g.rate A B x := by
  ext x
  by_cases hx : x ≤ A <;> simp [massRow, surePart, indicator, SignCert.c₁, hx, len, mul_sub]

private lemma mass_int (H : RowGeometry g A B) :
    IntervalIntegrable (massRow g A B) volume 0 1 := by
  rw [mass_eq]
  exact (sure_int g A B).sub (SignCert.rows_integrable H.weight H.domain).1

private lemma mass_total (H : RowGeometry g A B) :
    pathSurvival g g.Y B 1 * (∫ x in (0:ℝ)..1, massRow g A B x) =
      c_running * E g.rate 1 := by
  have e := transfer H 1 0 (f := fun _ ↦ 1) continuous_const (mass_int H) (by
    intro x
    simp [massRow, moment, pay_one H.domain.mass.1])
  rw [← e, ← H.first_eq]
  simp [test]

private lemma first_row (H : RowGeometry g A B) :
    (∫ x in (0:ℝ)..1, rowWeight g A B x * SignCert.c₁ g.rate A B x) = 0 := by
  have e := mass_total H
  rw [mass_eq, intervalIntegral.integral_sub (sure_int g A B)
    (SignCert.rows_integrable H.weight H.domain).1, mul_sub, sure_total H] at e
  exact (mul_eq_zero.mp (sub_eq_self.mp e)).resolve_left (exp_pos _).ne'

private lemma test_surplus (g : RunningGame) (A B : ℝ) (f : ℝ → ℝ) (s t : ℝ) :
    test g A B (v g.rate A B) 1 f s t =
      survives g s t * (max (v g.rate A B - threshold g s t) 0 *
        f (exposure g (Measure.dirac (v g.rate A B)) s t)) := by
  unfold test accept
  split
  next h => rw [max_eq_left (sub_nonneg.mpr h.le)]; ring
  next h => simp [max_eq_right (sub_nonpos.mpr (not_lt.mp h))]

private lemma second_row (H : RowGeometry g A B) :
    (∫ x in (0:ℝ)..1, rowWeight g A B x * SignCert.c₂ g.rate A B x) = 0 := by
  have i := (mass_int H).const_mul (v g.rate A B - g.a)
  have j := (SignCert.rows_integrable H.weight H.domain).2.1
  have e := transfer H (v g.rate A B) 1 (f := fun _ ↦ 1) continuous_const (i.add j) (by
    intro x
    simp only [moment, pay_one H.domain.mass.1, massRow, SignCert.c₂, H.a_eq]
    ring)
  simp only [test_surplus, mul_one] at e
  rw [H.second_eq, intervalIntegral.integral_add i j, intervalIntegral.integral_const_mul,
    mul_add, mul_left_comm _ (v g.rate A B - g.a), mass_total H] at e
  exact (mul_eq_zero.mp (add_eq_left.mp e.symm)).resolve_left (exp_pos _).ne'

private lemma depletion_row (H : RowGeometry g A B) :
    (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, survives g s t *
      (max (v g.rate A B - threshold g s t) 0 *
        (exposure g (Measure.dirac (v g.rate A B)) s t - 1/2))) =
      pathSurvival g g.Y B 1 * ∫ x in (0:ℝ)..1, rowWeight g A B x * SignCert.jRow g.rate A B x := by
  have e := transfer H (v g.rate A B) 1 (f := fun y ↦ y - 1/2) (by fun_prop)
    (SignCert.rows_integrable H.weight H.domain).2.2 (by
      intro x
      rw [moment, pay_center H.domain.mass.1]
      rfl)
  simpa only [test_surplus] using e

/-- The two stationary equations yield both zero rows. With the same
weight, the centered Dirac depletion equals the third row times the
positive probability of surviving up to the pending crossing. -/
theorem RowGeometry.rows (H : RowGeometry g A B) :
    ∃ (W : ℝ → ℝ) (scale : ℝ), 0 < scale ∧ SignCert.Weight g.rate A B W ∧
    (∫ x in (0:ℝ)..1, W x * SignCert.c₁ g.rate A B x) = 0 ∧
    (∫ x in (0:ℝ)..1, W x * SignCert.c₂ g.rate A B x) = 0 ∧
    (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, survives g s t *
      (max (SignCert.v g.rate A B - threshold g s t) 0 *
       (exposure g (Measure.dirac (SignCert.v g.rate A B)) s t - 1/2))) =
      scale * ∫ x in (0:ℝ)..1, W x * SignCert.jRow g.rate A B x :=
  ⟨rowWeight g A B, pathSurvival g g.Y B 1, exp_pos _, H.weight,
    first_row H, second_row H, depletion_row H⟩

end ProphetSeparation.WidthBarrier

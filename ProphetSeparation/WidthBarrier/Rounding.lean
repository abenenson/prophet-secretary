module

public import ProphetSeparation.WidthBarrier.Construction
import ProphetSeparation.Dyadic
import Mathlib.Tactic.Linarith

/-!
# Rounding and controller simulation

The same finite-range function applies to every label, including the
sure price. A controller on the grid can be simulated with the same
designated labels and state count by rounding only on reads.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.WidthBarrier

open MeasureTheory Finset

variable {n m N k S : ℕ}

/-- Downward rounding on a bounded interval, preserving the prize. -/
def grid (m : ℕ) (cap b x : ℝ) :=
  if x = b then b else (⌊min cap x * (m:ℝ)^2⌋₊ : ℝ) / (m:ℝ)^2

variable {cap b : ℝ}


theorem grid_measurable (m : ℕ) (cap b : ℝ) : Measurable (grid m cap b) := by
  refine Measurable.ite (measurableSet_singleton b) measurable_const ?_
  have h : Measurable (fun i : ℕ ↦ (i : ℝ) / (m:ℝ)^2) := measurable_of_countable _
  exact h.comp (((measurable_const.min measurable_id).mul_const ((m:ℝ)^2)).nat_floor)

theorem grid_fixes (m : ℕ) (cap b : ℝ) : grid m cap b b = b := by simp [grid]

theorem grid_zero (m : ℕ) (hc : 0 ≤ cap) (hb : cap < b) : grid m cap b 0 = 0 := by
  simp [grid, (hc.trans_lt hb).ne, min_eq_right hc]

theorem grid_error (hm : 0 < m) (hb : cap < b) {x : ℝ}
    (hx : x ∈ Set.Icc 0 cap ∨ x = b) :
    grid m cap b x ≤ x ∧ x < grid m cap b x + 1 / (m:ℝ)^2 := by
  rcases hx with hx|rfl
  · rw [grid, ite_eq_right (hx.2.trans_lt hb).ne, min_eq_right hx.2, ← add_div]
    have hp : 0 < (m:ℝ)^2 := by positivity
    exact ⟨(div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg hx.1 hp.le)),
      (lt_div_iff₀ hp).mpr (Nat.lt_floor_add_one _)⟩
  rw [grid_fixes]
  exact ⟨le_rfl,lt_add_of_pos_right _ (by positivity)⟩

theorem grid_finite (m : ℕ) (cap b : ℝ) : (Set.range (grid m cap b)).Finite := by
  let F := (range (⌊cap * (m:ℝ)^2⌋₊ + 1)).image fun j : ℕ ↦ (j:ℝ) / (m:ℝ)^2
  refine (insert b F).finite_toSet.subset ?_
  rintro _ ⟨x,rfl⟩
  by_cases he : x = b
  · simp [he, grid]
  rw [grid, ite_eq_right he]
  exact mem_insert_of_mem (mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le
    (Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_left cap x) (sq_nonneg _)))),rfl⟩)

private lemma atomic_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {L : Law}
    (h : General.Represents μ L) : General.atomic L = μ := by
  refine Measure.ext fun E he ↦ ?_
  rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (measure_ne_top μ _),
    ← integral_indicator_one he, ← integral_indicator_one he, h.integral,
    (General.atomic_represents _).integral]

section Transport

variable {I J : General.Instance n} {f : ℝ → ℝ}

/-- Coordinatewise transformation preserves independent draws. -/
theorem map_draws (hf : Measurable f) (h : ∀ i, J.law i = (I.law i).map f) :
    MeasurePreserving (fun x i ↦ f (x i)) (Measure.pi I.law) (Measure.pi J.law) := by
  have : ∀ i, SigmaFinite ((I.law i).map f) := fun i ↦ by rw [← h]; infer_instance
  refine ⟨Measurable.of_eval (fun i ↦ hf.comp (measurable_pi_apply i)),?_⟩
  exact (Measure.pi_map_pi (μ := I.law) (f := fun _ ↦ f)
    (fun _ ↦ hf.aemeasurable)).trans (congrArg Measure.pi (funext h).symm)

theorem map_populations (h : ∀ i, J.law i = (I.law i).map f)
    (hf : ∀ x, 0 ≤ x → 0 ≤ f x) {s : Fin n} (hp : Populations I s m N) :
    Populations J s m N := by
  obtain ⟨⟨a,ha,he⟩,hm,hN,R,Z,hr,hz,hd,hc,hR,hZ⟩ := hp
  refine ⟨⟨f a,hf a ha,by rw [h,he,Measure.map_dirac]⟩,hm,hN,R,Z,hr,hz,hd,hc,?_,?_⟩
  · intro i hi j hj
    rw [h,h,hR i hi j hj]
  intro i hi j hj
  rw [h,h,hZ i hi j hj]

/-- Rounding the maximum loses at most one grid step, independently of
the number of labels. -/
theorem map_prophet (hf : Measurable f) (h : ∀ i, J.law i = (I.law i).map f)
    {e : ℝ} (he : 0 ≤ e) (hx : ∀ i, ∀ᵐ x ∂I.law i, f x ≤ x ∧ x ≤ f x + e) :
    General.prophet J ≤ General.prophet I ∧ General.prophet I ≤ General.prophet J + e := by
  have hm := map_draws hf h
  have hi := (hm.integrable_comp J.finite.aestronglyMeasurable).mpr J.finite
  have hu := integral_map hm.measurable.aemeasurable (f := best)
    (by rw [hm.map_eq]; exact J.finite.aestronglyMeasurable)
  rw [hm.map_eq] at hu
  have ha : ∀ᵐ x ∂Measure.pi I.law, ∀ i, f (x i) ≤ x i ∧ x i ≤ f (x i) + e :=
    ae_all_iff.mpr fun i ↦ (measurePreserving_eval I.law i).quasiMeasurePreserving.ae (hx i)
  unfold General.prophet
  rw [hu]
  constructor
  · exact integral_mono_ae hi I.finite (ha.mono fun _ hy ↦ General.best_mono fun i ↦ (hy i).1)
  have hc : (∫ _ : Draw n, e ∂Measure.pi I.law) = e := by simp
  conv_rhs => rhs; rw [← hc]
  erw [← integral_add hi (integrable_const _)]
  refine integral_mono_ae I.finite (hi.add (integrable_const _)) ?_
  filter_upwards [ha] with x hy
  by_cases hn : (univ : Finset (Fin n)).Nonempty
  · rw [best, dite_eq_left hn]
    exact sup'_le _ _ fun i _ ↦ (hy i).2.trans
      (add_le_add_left (General.le_best (fun j ↦ f (x j)) i) _)
  simp [best,hn,he]

private def mapTimed (f : ℝ → ℝ) (o : Timed n) : Timed n := (o.1,o.2.1,f o.2.2)

def mapRecord (f : ℝ → ℝ) (r : Record n) : Record n :=
  fun i ↦ ((r i).1,(r i).2.1,(r i).2.2.1,f (r i).2.2.2)

theorem mapRecord_measurable (hf : Measurable f) :
    Measurable (mapRecord (n := n) f) := by
  refine Measurable.of_eval fun i ↦ ?_
  unfold mapRecord
  fun_prop

private lemma record_map (h0 : f 0 = 0) (A : Finset (Fin n)) (l : List (Timed n)) :
    record A (l.map (mapTimed f)) = mapRecord f (record A l) := by
  induction l with
  | nil => funext i; simp [record,mapRecord,h0]
  | cons o l ih =>
    rcases o with ⟨j,t,v⟩
    funext i
    by_cases h : i = j ∧ j ∈ A
    · simp [record,mapRecord,mapTimed,h]
    simp only [List.map_cons, mapTimed,record,h,↓reduceIte,ih]
    simp [mapRecord,h]

variable (C : Controller n k S) (free : Option (Fin n))

/-- Simulate C by applying f to the current value and all record values,
including the free label when present. -/
def Controller.simulate (C : Controller n k S) (hf : Measurable f) : Controller n k S where
  K := C.K
  budget := C.budget
  init := C.init
  step r y a i t x := C.step r y (mapRecord f a) i t (f x)
  borel r y i a :=
    (((mapRecord_measurable hf).comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk (hf.comp (measurable_snd.comp measurable_snd))))
      (C.borel r y i a)

private lemma state_map (hf : Measurable f) (h0 : f 0 = 0) (l : List (Timed n)) :
    (C.simulate hf).state free l = C.state free (l.map (mapTimed f)) := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    rcases o with ⟨i,t,x⟩
    simp only [List.map_cons,mapTimed,Controller.state,ih,List.length_map,record_map h0]
    rfl


private lemma play_map (hf : Measurable f) (h0 : f 0 = 0) (t x : Draw n)
    (hx : ∀ i, f (x i) ≤ x i) (l : List (Timed n)) (w : List (Fin n)) :
    playTimed (C.policy free) t (f ∘ x) (l.map (mapTimed f)) w ≤
      playTimed ((C.simulate hf).policy free) t x l w := by
  induction w generalizing l with
  | nil => exact le_rfl
  | cons i w ih =>
    have hd : (C.simulate hf).policy free l i (t i) (x i) =
        C.policy free (l.map (mapTimed f)) i (t i) (f (x i)) :=
      congrArg Option.isNone (state_map C free hf h0 ((i,t i,x i) :: l))
    rw [playTimed,playTimed,hd,Function.comp_apply]
    split
    · exact hx i
    exact ih ((i,t i,x i) :: l)

theorem Controller.simulate_reward (hf : Measurable f) (h0 : f 0 = 0)
    (h : ∀ i, J.law i = (I.law i).map f) (hx : ∀ i, ∀ᵐ x ∂I.law i, f x ≤ x) :
    C.reward J free ≤ (C.simulate hf).reward I free := by
  have hm : MeasurePreserving (fun z : Sample n ↦ (z.1,f ∘ z.2)) (sampleLaw I) (sampleLaw J) :=
    (MeasurePreserving.id (dates n)).prod (map_draws hf h)
  have hi := Controller.integrable_payoff J C free
  have he := integral_map hm.measurable.aemeasurable (f := payoff (C.policy free))
    (by rw [hm.map_eq]; exact hi.aestronglyMeasurable)
  rw [hm.map_eq] at he
  unfold Controller.reward timedReward
  rw [he]
  refine integral_mono_ae ((hm.integrable_comp hi.aestronglyMeasurable).mpr hi)
    (Controller.integrable_payoff _ _ _) ?_
  have ha : ∀ᵐ x ∂Measure.pi I.law, ∀ i, f (x i) ≤ x i :=
    ae_all_iff.mpr fun i ↦ (measurePreserving_eval I.law i).quasiMeasurePreserving.ae (hx i)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae ha] with z hz
  exact play_map C free hf h0 z.1 z.2 hz [] _

end Transport

variable (G : BaseGame) (D : Pools n m N)

private lemma grid_law (hN : 0 < N) (hb : G.cap < prize G N) (i : Fin n) :
    ∃ L, General.atomic L = (offerLaw G D i).map (grid m G.cap (prize G N)) := by
  let f := grid m G.cap (prize G N)
  have hf := grid_measurable m G.cap (prize G N)
  have hfin := grid_finite m G.cap (prize G N)
  have := offerLaw_prob G D hN i
  have : IsProbabilityMeasure ((offerLaw G D i).map f) := by
    constructor
    rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ,measure_univ]
  have hs : ∀ᵐ x ∂(offerLaw G D i).map f, x ∈ hfin.toFinset := by
    apply (ae_map_iff hf.aemeasurable hfin.toFinset.finite_toSet.measurableSet).mpr
    exact ae_of_all _ fun x ↦ hfin.mem_toFinset.mpr ⟨x,rfl⟩
  have hp : ∀ x ∈ hfin.toFinset, 0 ≤ x := by
    intro x hx
    obtain ⟨y,rfl⟩ := hfin.mem_toFinset.mp hx
    unfold grid
    split
    · exact (cap_nonneg G).trans hb.le
    positivity
  obtain ⟨L,hL⟩ := General.finite_law _ hs hp
  exact ⟨L,atomic_eq hL⟩

/-- A single finite instance for all controllers. Both populations keep
their designated sizes, and the sure price uses the same grid. -/
theorem rounded_instance (hm : 0 < m) (hN : 0 < N) (hb : G.cap < prize G N) :
    let I := unrounded G D hN hb
    ∃ J : Instance n,
      (∀ i, (General.embed J).law i = (I.law i).map (grid m G.cap (prize G N))) ∧
      Populations (General.embed J) D.s m N ∧
      prophet J ≤ General.prophet I ∧ General.prophet I ≤ prophet J + 1/(m:ℝ)^2 ∧
      ∀ k S (C : Controller n k S) free,
        C.reward (General.embed J) free ≤
          (C.simulate (grid_measurable m G.cap (prize G N))).reward I free := by
  let I := unrounded G D hN hb
  choose J hJ using grid_law G D hN hb
  let f := grid m G.cap (prize G N)
  have he : ∀ i, (General.embed J).law i = (I.law i).map f := hJ
  have href (i) : ∀ᵐ x ∂I.law i, f x ≤ x ∧ x ≤ f x + 1/(m:ℝ)^2 :=
    (offerLaw_support G D i).mono fun _ hx ↦
      (grid_error hm hb hx).imp_right le_of_lt
  have hf := grid_measurable m G.cap (prize G N)
  have hp := map_prophet hf he (by positivity) href
  rw [General.prophet_embed] at hp
  refine ⟨J,he,map_populations he ?_ (unrounded_populations G D hm hN hb),hp.1,hp.2,
    fun _ _ C free ↦ C.simulate_reward free hf (grid_zero _ (cap_nonneg G) hb) he
      (fun i ↦ (href i).mono fun _ hx ↦ hx.1)⟩
  intro x hx
  unfold f grid
  split
  · exact (cap_nonneg G).trans hb.le
  positivity

end ProphetSeparation.WidthBarrier

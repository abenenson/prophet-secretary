module

public import ProphetSeparation.WidthBarrier.CountMoments
public import ProphetSeparation.WidthBarrier.Hybrid
public import ProphetSeparation.Flags.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Two independent populations with two-point laws

The unit population pays one on success. Each remaining label pays the
same intermediate price on a rare success. We will separate the cases
of zero, one and multiple rare successes before averaging the clocks.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Online.Rare
open WidthBarrier MeasureTheory Finset

variable {n m N : ℕ}

/-- Total expected count of intermediate offers. -/
def gamma (m : ℕ) := 1 / (32000*(m:ℝ))

/-- Failure probability of each unit label. -/
def miss (m : ℕ) := 1 - 1/(m:ℝ)

/-- The intermediate price is the chance of a success in half the unit population. -/
def price (m : ℕ) := 1 - miss m ^ (m/2)

/-- Success probability of an intermediate offer. -/
def chance (m N : ℕ) := gamma m / ((N:ℝ)+1)

theorem miss_mem (hm : 2 ≤ m) : miss m ∈ Set.Ioo (0:ℝ) 1 := by
  have h : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  exact ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr h),sub_lt_self _ (by positivity)⟩

theorem price_mem (hm : 2 ≤ m) : price m ∈ Set.Ioo (0:ℝ) 1 := by
  have h := miss_mem hm
  exact ⟨sub_pos.mpr (pow_lt_one₀ h.1.le h.2 (by omega)),sub_lt_self _ (pow_pos h.1 _)⟩

theorem gamma_mem (hm : 2 ≤ m) : gamma m ∈ Set.Ioc (0:ℝ) (1/4) := by
  have h : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  unfold gamma
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem chance_mem (hm : 2 ≤ m) (N : ℕ) : chance m N ∈ Set.Ioo (0:ℝ) 1 := by
  have h := gamma_mem hm
  refine ⟨div_pos h.1 (by positivity),lt_of_le_of_lt (div_le_self h.1.le ?_) ?_⟩
  · simp
  · exact h.2.trans_lt (by norm_num)

def coin (a p : ℝ) (ha : 0 < a) (hp : p ∈ Set.Ioo (0:ℝ) 1) : Law where
  support := {0,a}
  mass x := if x = 0 then 1-p else p
  value_nonneg := by simp [ha.le]
  mass_nonneg := by intro v _; split <;> linarith [hp.1,hp.2]
  total := by simp [ha.ne',ha.ne]

structure Pool (n m N : ℕ) where
  R : Finset (Fin n)
  B : Finset (Fin n)
  size : 2 ≤ m
  units : R.card = m
  rare : B.card = N+1
  apart : Disjoint R B
  cover : R ∪ B = univ

theorem pool_exists (hm : 2 ≤ m) : Nonempty (Pool (m+N+1) m N) := by
  obtain ⟨R,hR,hr⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin (m+N+1)))) (n := m) (by simp; omega)
  exact ⟨⟨R,univ \ R,hm,hr,by rw [card_sdiff_of_subset hR,hr,card_univ,Fintype.card_fin]; omega,
    disjoint_left.mpr fun _ hi hj ↦ (mem_sdiff.mp hj).2 hi,union_sdiff_of_subset hR⟩⟩

variable (D : Pool n m N)

def game : Instance n := fun i ↦ if i ∈ D.R then
  coin 1 (1-miss m) zero_lt_one
    ⟨sub_pos.mpr (miss_mem D.size).2,sub_lt_self _ (miss_mem D.size).1⟩
  else coin (price m) (chance m N) (price_mem D.size).1 (chance_mem D.size N)

abbrev offers := General.embed (game D)
abbrev marks := Measure.pi (offers D).law

theorem marks_integrable (f : Draw n → ℝ) : Integrable f (marks D) :=
  General.integrable_joint (I := game D) (m := (offers D).law)
    (fun _ ↦ General.atomic_represents _) f

theorem rare_iff (i : Fin n) : i ∈ D.B ↔ i ∉ D.R := by
  have h : i ∈ D.R ∪ D.B := by simp [D.cover]
  exact ⟨fun hi hr ↦ disjoint_left.mp D.apart hr hi,(mem_union.mp h).resolve_left⟩

def valid (v : Draw n) : Prop :=
  ∀ i, v i = 0 ∨ v i = if i ∈ D.R then 1 else price m

theorem valid_ae : ∀ᵐ v ∂marks D, valid D v := by
  filter_upwards [General.ae_support (I := game D) (m := (offers D).law)
    (fun _ ↦ General.atomic_represents _)] with v hv
  intro i
  have h := Fintype.mem_piFinset.mp hv i
  by_cases hi : i ∈ D.R <;> simpa [game,coin,hi] using h

theorem zero_mass (i : Fin n) :
    ((offers D).law i).real {0} = if i ∈ D.R then miss m else 1-chance m N := by
  have h := (General.atomic_represents (game D i)).mass 0
    (by unfold game; split <;> simp [coin])
  rw [show (offers D).law i = General.atomic (game D i) from rfl,h]
  unfold game
  split <;> simp [coin]

theorem law_types : LawTypes 2 (offers D) ∧ ¬LawTypes 1 (offers D) := by
  refine ⟨⟨fun i ↦ if i ∈ D.R then 0 else 1,?_⟩,?_⟩
  · intro i j h
    change General.atomic (game D i) = General.atomic (game D j)
    by_cases hi : i ∈ D.R <;> by_cases hj : j ∈ D.R <;> simp_all [game]
  obtain ⟨i,hi⟩ := card_pos.mp (D.units.symm ▸ (by have := D.size; omega) : 0 < D.R.card)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < D.B.card by rw [D.rare]; omega)
  rintro ⟨c,hc⟩
  have h := congrArg (fun μ : Measure ℝ ↦ μ.real {0}) (hc i j (Subsingleton.elim _ _))
  have hj' := (rare_iff D j).mp hj
  simp only [zero_mass,hi,hj',ite_true,ite_false] at h
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by have := D.size; omega)
  have hle : chance m N ≤ gamma m := div_le_self (gamma_mem D.size).1.le (by simp)
  have hlt : gamma m < 1/(m:ℝ) := one_div_lt_one_div_of_lt hm (by linarith)
  unfold miss at h
  linarith

theorem nondegenerate (i : Fin n) : 0 < (offers D).law i {0} ∧ (offers D).law i {0} < 1 := by
  have h : ((offers D).law i).real {0} ∈ Set.Ioo (0:ℝ) 1 := by
    rw [zero_mass]
    split
    · exact miss_mem D.size
    exact ⟨sub_pos.mpr (chance_mem D.size N).2, sub_lt_self _ (chance_mem D.size N).1⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top ((offers D).law i) {0})]
  exact ⟨ENNReal.ofReal_pos.mpr h.1,ENNReal.ofReal_lt_one.mpr h.2⟩

theorem valid.mem {v : Draw n} (h : valid D v) (i : Fin n) :
    v i ∈ Set.Icc (0:ℝ) 1 := by
  rcases h i with e | e
  · simp [e]
  rw [e]
  split
  · simp
  exact Set.Ioo_subset_Icc_self (price_mem D.size)

theorem online_le : General.online (offers D) ≤ 1 := by
  refine (Flags.online_le_prophet _).trans ?_
  have h : (∫ _ : Draw n, (1:ℝ) ∂marks D) = 1 := by simp
  refine (integral_mono_ae (offers D).finite (integrable_const 1) ?_).trans_eq h
  filter_upwards [valid_ae D] with v hv
  unfold best
  split
  · exact sup'_le _ _ fun i _ ↦ (hv.mem D i).2
  exact zero_le_one

theorem online_pos : 0 < General.online (offers D) := by
  let π : Policy n := fun _ _ _ ↦ true
  have hπ : General.Admissible π := by intro X _ l _ i v _; simp [π]
  refine lt_of_lt_of_le ?_ (General.reward_le_online (offers D) hπ)
  have hn : 0 < n := by
    have h := D.R.card_le_univ
    rw [Fintype.card_fin,D.units] at h
    exact lt_of_lt_of_le (by have := D.size; omega) h
  have aux : ∀ l, 0 < l → 0 < General.play (offers D) π l univ [] := by
    rintro (_|l) hl
    · omega
    rw [General.play]
    simp only [π,ite_true,General.nextMean]
    refine div_pos (sum_pos (fun i _ ↦ ?_) (card_pos.mp (by simpa using hn))) (by simpa using hn)
    change 0 < ∫ v, v ∂General.atomic (game D i)
    rw [(General.atomic_represents _).integral]
    have hp := price_mem D.size
    have hq := chance_mem D.size N
    have hm := miss_mem D.size
    unfold game
    split
    · simp [coin,Law.mean,hm.2]
    simp [coin,Law.mean,hp.1.ne,hp.1.ne']
    exact mul_pos hq.1 hp.1
  exact aux n hn

/-- Require success on A and failure on B, leaving other coordinates free. -/
def event (A B : Finset (Fin n)) (v : Draw n) : ℝ :=
  if (∀ i ∈ A, v i ≠ 0) ∧ (∀ i ∈ B, v i = 0) then 1 else 0

theorem event_mean (A B E : Finset (Fin n)) (hA : A ⊆ D.B) (hB : B ⊆ D.B)
    (hE : E ⊆ D.R) (hd : Disjoint A B) :
    (∫ v, event A (B ∪ E) v ∂marks D) =
      chance m N ^ A.card * (1-chance m N)^B.card * miss m ^ E.card := by
  let U (i : Fin n) : Set ℝ :=
    if i ∈ A then {0}ᶜ else if i ∈ B ∪ E then {0} else Set.univ
  have hu (i) : MeasurableSet (U i) := by unfold U; split_ifs <;> measurability
  have he := D.apart.mono_left hE
  have hab : Disjoint A (B ∪ E) := disjoint_union_right.mpr ⟨hd,(he.mono_right hA).symm⟩
  have h : event A (B ∪ E) = (Set.univ.pi U).indicator 1 := by
    ext v
    have hmem : v ∈ Set.univ.pi U ↔
        (∀ i ∈ A, v i ≠ 0) ∧ (∀ i ∈ B ∪ E, v i = 0) := by
      simp only [Set.mem_pi,Set.mem_univ,forall_true_left]
      refine ⟨fun hv ↦ ⟨fun i hi ↦ by simpa [U,hi] using hv i,
        fun i hi ↦ by
          simpa only [U,hi,disjoint_left.mp hab.symm hi,ite_false,ite_true,
            Set.mem_singleton_iff] using hv i⟩,?_⟩
      intro hv i
      unfold U
      split_ifs with ha hb
      · exact hv.1 i ha
      · exact hv.2 i hb
      exact Set.mem_univ _
    simp [event,Set.indicator,hmem]
  rw [h,integral_indicator_one (.univ_pi hu),measureReal_def,marks,Measure.pi_pi,
    ENNReal.toReal_prod]
  have hu' (i) : ((offers D).law i).real (U i) =
      (if i ∈ A then chance m N else 1) *
      (if i ∈ B then 1-chance m N else 1) *
      (if i ∈ E then miss m else 1) := by
    by_cases ha : i ∈ A
    · have hn := (rare_iff D i).mp (hA ha)
      simp [U,ha,disjoint_left.mp hd ha,disjoint_left.mp he.symm (hA ha)]
      rw [probReal_compl_eq_one_sub (measurableSet_singleton (0:ℝ)),zero_mass,ite_eq_right hn]
      ring
    by_cases hb : i ∈ B
    · have hn := (rare_iff D i).mp (hB hb)
      simp [U,ha,hb,disjoint_left.mp he.symm (hB hb),zero_mass,hn]
    by_cases hx : i ∈ E
    · simp [U,ha,hb,hx,zero_mass,hE hx]
    simp [U,ha,hb,hx]
  simp_rw [← measureReal_def,hu',prod_mul_distrib,← prod_filter]
  simp

end ProphetSeparation.Online.Rare

module

public import ProphetSeparation.WidthBarrier.Counters
public import ProphetSeparation.Flags.Result

/-!
# One-state controllers and designated flags

`memoryBound_zero_one` identifies the timed controller guarantee with the
first-eligible constant. Fixing the dates by rank gives a first-eligible
table on every live history. Conversely, a positional rule with any flag budget
can be run by a one-state controller with the same designation.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WidthBarrier
open Finset

variable {n : ℕ} (C : Controller n 0 1) (d : ℕ → ℝ)

private def eligibility : FirstEligible n :=
  fun r i v ↦ (C.step r C.init (record ∅ []) i (d r) v).isNone

private lemma blank_record (h : List (Timed n)) :
    record (visible C none) h = record ∅ [] := by
  have he : C.K = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero C.budget)
  induction h with
  | nil => rfl
  | cons a h ih =>
    obtain ⟨i,t,v⟩ := a
    funext j
    simp [record, visible, he] at ih ⊢
    exact congrFun ih j

private lemma live_step (h : History n) (i : Fin n) (v : ℝ)
    (hl : C.state none (stamp d h) = some C.init) :
    C.state none (stamp d ((i,v) :: h)) =
      C.step h.length C.init (record ∅ []) i (d h.length) v := by
  have hs : (stamp d h).length = h.length := by
    clear hl
    induction h with
    | nil => rfl
    | cons a h ih =>
      obtain ⟨j,w⟩ := a
      simp [stamp, ih]
  rw [stamp, Controller.state, hl, hs, blank_record]
  rfl

-- No equality of policies is required at histories after a stop.
private lemma fixed_play (J : Instance n) (t : ℕ) (S : Finset (Fin n)) (h : History n)
    (hl : C.state none (stamp d h) = some C.init) :
    General.play (General.embed J) (fixedDates C none d) t S h =
      play J (first (eligibility C d)) t S h := by
  induction t generalizing S h with
  | zero => rfl
  | succ t ih =>
    rw [General.play, General.nextMean, play, nextMean]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    refine ((General.atomic_represents (J i)).integral _).trans ?_
    apply congrArg (J i).mean
    funext v
    have he := live_step C d h i v hl
    have ha : fixedDates C none d h i v =
        (C.state none (stamp d ((i,v) :: h))).isNone := rfl
    simp only [ha, he, first, eligibility]
    refine ite_congr rfl (fun _ ↦ rfl) fun hn ↦ ?_
    apply ih
    rw [he]
    cases hx : C.step h.length C.init (record ∅ []) i (d h.length) v with
    | none => simp [hx] at hn
    | some y => exact congrArg some (Subsingleton.elim _ _)

private lemma memory_le_first : memoryBound 0 1 ≤ c_first := by
  apply le_c_first
  intro m hm J
  obtain ⟨e, he⟩ := exists_best_table J
  refine ⟨e, ?_⟩
  by_cases hp : 0 < prophet J
  · apply (le_div_iff₀ hp).mp
    apply memoryBound_le hm J hp (by decide)
    intro D
    apply div_le_div_of_nonneg_right _ hp.le
    apply Controller.reward_le_of_fixed_dates
    intro dates
    exact (fixed_play D dates J m univ [] rfl).le.trans (he _)
  have hn := (Flags.value_nonneg (General.embed J) 0).trans
    (Flags.value_le_prophet (General.embed J) 0)
  rw [General.prophet_embed] at hn
  rw [le_antisymm (le_of_not_gt hp) hn, mul_zero]
  exact reward_nonneg J _

/-- A positional flag table embeds in the one-state controller class with
the same designation. Restricting the outer infimum to finite supports
preserves this direction of comparison. -/
theorem _root_.ProphetSeparation.Flags.D_le_memoryBound (k : ℕ) :
    Flags.D k ≤ memoryBound k 1 := by
  unfold memoryBound
  apply le_csInf
  · obtain ⟨_, m, hm, J, hp, _⟩ := finiteRatios_nonempty
    exact ⟨_, m, hm, J, hp, rfl⟩
  rintro _ ⟨m, hm, J, hp, rfl⟩
  apply (mul_le_mul_iff_left₀ hp).mp
  have hd := Flags.D_mul_prophet_le_value (General.embed J) k hm
  rw [General.prophet_embed] at hd
  refine hd.trans (csSup_le (Flags.value_nonempty _ _) ?_)
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨D, _, _, he⟩ := flag_inclusion (General.embed J) r hr
  rw [← he]
  exact (div_le_iff₀ hp).mp (le_csSup ⟨1, (controller_ratios J hp k (S := 1)
    (by decide)).2.1⟩ ⟨D, rfl⟩)

/-- A timed controller cannot exceed the unrestricted guarantee. Fixing
the dates gives an admissible policy, and finite supports suffice to take
the infimum for the unrestricted benchmark. -/
theorem memoryBound_le_c_adaptive (k S : ℕ) (hS : 0 < S) :
    memoryBound k S ≤ c_adaptive := by
  rw [c_adaptive_eq_c_finite]
  apply le_csInf finiteRatios_nonempty
  rintro _ ⟨m, hm, J, hp, rfl⟩
  apply memoryBound_le hm J hp hS
  intro D
  apply div_le_div_of_nonneg_right _ hp.le
  have h := D.reward_le_online (General.embed J) none
  rwa [General.online_embed] at h

/-- With no designated labels and one writable state, allowing arrival dates
gives exactly the first-eligible guarantee. -/
theorem memoryBound_zero_one : memoryBound 0 1 = c_first :=
  le_antisymm memory_le_first (by simpa only [Flags.D_zero] using Flags.D_le_memoryBound 0)

end ProphetSeparation.WidthBarrier

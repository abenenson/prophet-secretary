module

public import ProphetSeparation.WidthBarrier.Counters
public import ProphetSeparation.Flags.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Upper budgets for a bounded number of laws

`upper_budgets` gives controllers attaining the global target with the stated
numbers of flags and bits. `bits_attained` and `flags_attained` ensure the
minimum budgets are feasible, including at zero error.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.WidthBarrier

open Finset Filter ProphetSeparation.Flags
open scoped Topology

variable {n d k : ℕ} {ε : ℝ}


/-- One sure offer and two populations give at most three laws. -/
theorem TwoPopulations.types {I : General.Instance n} (h : TwoPopulations I)
    (hd : 3 ≤ d) : LawTypes d I := by
  obtain ⟨s,m,N,_,_,_,A,B,_,_,_,hu,ha,hb⟩ := h
  let c (i : Fin n) : Fin d := if i = s then ⟨0, by omega⟩ else
    if i ∈ A then ⟨1, by omega⟩ else ⟨2, by omega⟩
  have mem (i : Fin n) (h : i ≠ s) (h' : i ∉ A) : i ∈ B := by
    have hi : i ∈ A ∪ B := hu.symm ▸ mem_erase.mpr ⟨h, mem_univ i⟩
    exact (mem_union.mp hi).resolve_left h'
  refine ⟨c, fun i j hij ↦ ?_⟩
  have he := congrArg Fin.val hij
  unfold c at he
  split_ifs at he <;> simp only at he <;> first
    | contradiction
    | exact ha i (by assumption) j (by assumption)
    | exact hb i (mem _ (by assumption) (by assumption)) j (mem _ (by assumption) (by assumption))
    | grind

-- Pick one finite representation per law class. Equal measures can admit
-- different finite presentations, for example by adding zero-mass atoms.
private lemma rounded_classes (I : General.Instance n) (hn : 0 < n) (j : ℕ)
    {c : Fin n → Fin d} (hc : ∀ i l, c i = c l → I.law i = I.law l) :
    ∃ J : Instance n, (∀ i, General.Represents (General.rounded I j i) (J i)) ∧
      ∀ i l, c i = c l → J i = J l := by
  obtain ⟨J,hJ⟩ := General.rounded_finite I j
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨fun i ↦ J (Function.invFun c (c i)), fun i ↦ ?_, fun i l h ↦ by simp only [h]⟩
  have he := hc (Function.invFun c (c i)) i (Function.invFun_eq ⟨i,rfl⟩)
  have h := hJ (Function.invFun c (c i))
  unfold General.rounded at *
  rwa [he] at h

private lemma loss (he : 0 < ε) (hk : 1 / (2 * ε) ≤ (k : ℝ)) :
    c_adaptive - ε < c_adaptive / (1 + 1 / (4 * (k : ℝ))) := by
  have hp : 0 < (k : ℝ) := lt_of_lt_of_le (by positivity) hk
  have h := (div_le_iff₀ (by positivity : 0 < 2 * ε)).mp hk
  rw [lt_div_iff₀ (by positivity)]
  field_simp
  linarith only [c_le_one, he, h]

private lemma exact_bound (I : General.Instance n) (hn : 0 < n)
    (hp : 0 < General.prophet I) (he : 0 ≤ ε) :
    (c_adaptive - ε) * General.prophet I ≤ General.online I :=
  (le_div_iff₀ hp).mp ((sub_le_self _ he).trans (c_adaptive_le hn I hp))

/-- Each instance with at most `d` laws has both a flag controller and a counter
controller attaining the global guarantee. The construction ignores dates. -/
theorem upper_budgets (I : General.Instance n) (hn : 0 < n) (hI : LawTypes d I)
    (hp : 0 < General.prophet I) (he : 0 ≤ ε) :
    (∃ C : Controller n (flagBudget n ε) 1, C.dateFree ∧ C.flagsOnly ∧
      (c_adaptive - ε) * General.prophet I ≤ C.reward I none) ∧
    (∃ C : Controller n 0 (2 ^ (d * Nat.clog 2 (flagBudget n ε + 1))), C.dateFree ∧
      (c_adaptive - ε) * General.prophet I ≤ C.reward I none) := by
  by_cases hf : flagBudget n ε = n
  · rw [hf]
    obtain ⟨F,hdF,hF,hv⟩ := optimal_flags I
    obtain ⟨C,hdC,hw⟩ := optimal_counters I hI
    have h := exact_bound I hn hp he
    exact ⟨⟨F,hdF,hF,h.trans_eq hv.symm⟩, ⟨C,hdC,h.trans_eq hw.symm⟩⟩
  have he' : 0 < ε := he.lt_of_ne (fun h ↦ hf (by simp [flagBudget, ← h]))
  have hk : flagBudget n ε = ⌈1 / (2 * ε)⌉₊ := by
    unfold flagBudget at *
    rw [ite_eq_right he'.ne'] at hf ⊢
    exact min_eq_right (by omega)
  have hk' : 0 < flagBudget n ε := hk.symm ▸ Nat.one_le_ceil_iff.mpr (by positivity)
  let a := c_adaptive / (1 + 1 / (4 * (flagBudget n ε : ℝ)))
  have ha : c_adaptive - ε < a := loss he' (by rw [hk]; exact Nat.le_ceil _)
  obtain ⟨j,hj⟩ := ((General.limit_prophet I).const_mul a).eventually
    (lt_mem_nhds (mul_lt_mul_of_pos_right ha hp)) |>.exists
  obtain ⟨c,hc⟩ := hI
  obtain ⟨J,hJ,hclass⟩ := rounded_classes I hn j hc
  change (c_adaptive - ε) * General.prophet I <
    a * ∫ x, best (General.truncate j x) ∂MeasureTheory.Measure.pi I.law at hj
  rw [← General.rounded_prophet I j hJ] at hj
  obtain ⟨K,hK,p,σ,hw⟩ := exists_scheduled J hn hk'
  let r := scheduled J K hK p σ
  have h : (c_adaptive - ε) * General.prophet I ≤ General.reward I (r.rounded j).policy :=
    hj.le.trans (hw.trans (rounded_play I j hJ r n univ [] [] rfl rfl))
  obtain ⟨F,hdF,hF,hr⟩ := flag_inclusion I _ (r.admissible j)
  obtain ⟨C,hdC,hv⟩ := scheduled_counters I J hclass K hK p σ j
  exact ⟨⟨F,hdF,hF,h.trans_eq hr.symm⟩, ⟨C,hdC,h.trans_eq hv.symm⟩⟩


/-- A class-specific budget of writable bits is feasible at its minimum.
The witness may depend on the instance. -/
theorem bits_attained (F : ClassAt n) (hn : 0 < n) (he : 0 ≤ ε) :
    ∀ I, F I → 0 < General.prophet I →
      ∃ C : Controller n 0 (2 ^ Bits F ε),
        (c_adaptive - ε) * General.prophet I ≤ C.reward I none := by
  let U : Set ℕ := {b | ∀ I, F I → 0 < General.prophet I →
    ∃ C : Controller n 0 (2 ^ b), (c_adaptive - ε) * General.prophet I ≤ C.reward I none}
  have hu : U.Nonempty := by
    refine ⟨n * Nat.clog 2 (n + 1), fun I _ hp ↦ ?_⟩
    have hI : LawTypes n I := ⟨id, fun _ _ h ↦ congrArg I.law h⟩
    obtain ⟨C,_,hC⟩ := optimal_counters I hI
    exact ⟨C,(exact_bound I hn hp he).trans_eq hC.symm⟩
  exact Nat.sInf_mem hu

/-- A class-specific budget of designated flags is feasible at its minimum.
The lower-bound model permits controllers to see dates. -/
theorem flags_attained (F : ClassAt n) (hn : 0 < n) (he : 0 ≤ ε) :
    ∀ I, F I → 0 < General.prophet I →
      ∃ C : Controller n (flagBudgetMin F ε) 1, C.flagsOnly ∧
        (c_adaptive - ε) * General.prophet I ≤ C.reward I none := by
  let U : Set ℕ := {k | ∀ I, F I → 0 < General.prophet I →
    ∃ C : Controller n k 1, C.flagsOnly ∧
      (c_adaptive - ε) * General.prophet I ≤ C.reward I none}
  have hu : U.Nonempty := by
    refine ⟨n, fun I _ hp ↦ ?_⟩
    obtain ⟨C,_,hf,hC⟩ := optimal_flags I
    exact ⟨C,hf,(exact_bound I hn hp he).trans_eq hC.symm⟩
  exact Nat.sInf_mem hu

/-- Upper bounds for every subclass with a common bound on the number of laws. -/
theorem budget_le (F : ClassAt n) (hF : ∀ I, F I → LawTypes d I) (hn : 0 < n) (he : 0 ≤ ε) :
    flagBudgetMin F ε ≤ flagBudget n ε ∧ Bits F ε ≤ d * Nat.clog 2 (flagBudget n ε + 1) := by
  constructor
  · unfold flagBudgetMin
    apply Nat.sInf_le
    intro I h hp
    obtain ⟨C,_,hc⟩ := (upper_budgets I hn (hF I h) hp he).1
    exact ⟨C,hc⟩
  unfold Bits
  apply Nat.sInf_le
  intro I h hp
  obtain ⟨C,_,hc⟩ := (upper_budgets I hn (hF I h) hp he).2
  exact ⟨C,hc⟩

/-- In particular, one sure offer and two populations require at most the
three-law upper budgets. -/
theorem two_budget_le (hn : 0 < n) (he : 0 ≤ ε) :
    flagBudgetMin (TwoPopulations (n := n)) ε ≤ flagBudget n ε ∧
      Bits (TwoPopulations (n := n)) ε ≤ 3 * Nat.clog 2 (flagBudget n ε + 1) :=
  budget_le _ (fun _ h ↦ TwoPopulations.types h le_rfl) hn he

end ProphetSeparation.WidthBarrier

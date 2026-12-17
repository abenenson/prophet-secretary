module

public import ProphetSeparation.Online.Registers
public import ProphetSeparation.Online.Six
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace ProphetSeparation.Online
open Finset

open Flags

open WidthBarrier

/-- For finite-support instances the same-instance full-memory value
can be approximated uniformly in the number of offers. The first controller
has only presence flags and one state. The second has no designated labels,
and uses the better of exact law counts and counters for the chosen flags.
The constructed controllers ignore dates, although the model allows them to read dates. -/
theorem exists_controller_ge_of_lawTypes {n r : ℕ} (I : Instance n)
    (hr : LawTypes r (General.embed I))
    {ε : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) 1) :
    (∃ C : Controller n (flagLimit r ε) 1, C.dateFree ∧ C.flagsOnly ∧
      (1-ε) * General.online (General.embed I) ≤ C.reward (General.embed I) none) ∧
    (∃ C : Controller n 0 (2 ^ bitLimit n r ε), C.dateFree ∧
      (1-ε) * General.online (General.embed I) ≤ C.reward (General.embed I) none) := by
  obtain ⟨c,hc⟩ := hr
  obtain ⟨m,K,hk,b,t,rfl,ht⟩ := table I hc he
  have hw : (1-ε) * General.online (General.embed m.I) ≤
      General.reward (General.embed m.I) (m.rule K hk b t).policy := by
    rw [General.online_embed,Six.reward_embed]
    exact ht
  obtain ⟨F,hdF,hF,hv⟩ := flag_inclusion (General.embed m.I) _ (m.legal hk b t)
  refine ⟨⟨F,hdF,hF,hw.trans_eq hv.symm⟩,?_⟩
  unfold bitLimit
  rcases le_total ((r-1) * Nat.clog 2 (n+1)) (r * Nat.clog 2 (flagLimit r ε + 1)) with h|h
  · rw [min_eq_left h]
    obtain ⟨C,hd,hh⟩ := exact_counts (General.embed m.I) (r := r) ⟨c,hc⟩
    refine ⟨C,hd,?_⟩
    rw [hh]
    exact mul_le_of_le_one_left (General.online_nonneg _) (sub_le_self _ he.1.le)
  · rw [min_eq_right h]
    obtain ⟨C,hd,hh⟩ := m.counters hc K hk b t
    exact ⟨C,hd,hw.trans_eq hh.symm⟩

end ProphetSeparation.Online

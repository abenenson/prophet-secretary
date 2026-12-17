module

public import ProphetSeparation.Online.Phase.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public noncomputable section
namespace ProphetSeparation.Online

open WidthBarrier Phase

/-- For every finite-support instance, the full-history online optimum
on that instance can be approximated with no designated labels. The
constructed controller ignores dates. Its bit bound depends only on the
accuracy, with explicit growth given by `polyBits_le`. -/
theorem poly_upper {n : ℕ} (I : Instance n) {ε : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) 1) :
    ∃ C : Controller n 0 (2 ^ polyBits ε), C.dateFree ∧
      (1-ε) * General.online (General.embed I) ≤ C.reward (General.embed I) none := by
  rcases (online_nonneg I).eq_or_lt with ho|ho
  · let C : Controller n 0 (2 ^ polyBits ε) :=
      { K := ∅
        budget := by simp
        init := ⟨0, by positivity⟩
        step := fun _ _ _ _ _ _ ↦ none
        borel := by intro _ _ _ a; cases a <;> simp }
    refine ⟨C,fun _ _ _ _ _ _ _ _ _ ↦ rfl,?_⟩
    rw [General.online_embed,← ho,mul_zero]
    exact Controller.reward_nonneg _ _ _
  let m : Phase.Market n := ⟨I,ho⟩
  let η := ε/100
  have a : Accuracy η := ⟨by unfold η;linarith [he.1],by unfold η;linarith [he.2]⟩
  obtain ⟨x,A,hx,ha,hu,hh,hg⟩ := m.scan a
  obtain ⟨p,s,hc⟩ := m.schedule a ha hu
  obtain ⟨R,hR⟩ := m.registry a s
  let q : Fin (p+1) → ℝ := fun j ↦ if j.val < p then m.floorZ η j.val else max (x-η) 0
  have ht := m.terminal (R := R) (q := q) a (left_le n p) hx ha hh hg hc
    (Fin.last p) (by simp [q])
  have h := m.compose s (R := R) (q := q) (fun r hr {_ _} hS hK ↦ hR hS hK r hr)
    (fun r hr ↦ ⟨⟨r,by omega⟩,by simp [q,hr]⟩) ht
  obtain ⟨B,hB⟩ := m.performance s h
  have hw : ((p+1)+1)*2^recordBits η ≤ 2^polyBits ε := by
    rw [bits_eq,pow_add]
    apply Nat.mul_le_mul_right
    exact le_trans (by have := s.size; omega)
      (Nat.le_pow_clog (by decide : 1 < 2) (phaseLimit η+3))
  obtain ⟨C,hd,hC⟩ := m.implement R q B hw
  refine ⟨C,hd,?_⟩
  rw [General.online_embed]
  have heq : 1-ε = 1-100*η := by unfold η;linarith
  exact (mul_le_mul_of_nonneg_right (heq.trans_le hB) ho.le).trans_eq hC.symm

end ProphetSeparation.Online

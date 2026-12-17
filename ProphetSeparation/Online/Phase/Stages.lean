module

public import ProphetSeparation.Online.Phase.Machine
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace ProphetSeparation.Online
open Finset PolyMemory
open scoped BigOperators

namespace Phase


variable {n b l p r t : ℕ} {η : ℝ}

namespace Market
variable (m : Market n) (R : Record (Fin n) b) (q : Fin l → ℝ)

def ready (η : ℝ) (t : ℕ) (B E : ℝ) :=
  ∃ U D : Finset (Fin n) → ℝ,
    (∀ S ∈ slice (Fin n) t, U S ∈ Set.Icc 0 B) ∧
    (∀ S ∈ slice (Fin n) t, 0 ≤ D S) ∧
    m.realizes R q (fun _ ↦ True) t U D ∧
    risk t (tolerance η) (1/20) m.V U D ≤ E

def stage (a : Accuracy η) (r t : ℕ) (z u c E : ℝ) :=
  ∃ U D : Finset (Fin n) → ℝ,
    (∀ S ∈ slice (Fin n) t, U S ∈ Set.Icc z u) ∧ stable (m.label a r) U ∧
    (∀ S ∈ slice (Fin n) t, 0 ≤ D S) ∧
    m.realizes R q (m.fits a r) t U D ∧
    risk t (tolerance η) c m.V U D ≤ E

def floorZ (η : ℝ) (r : ℕ) := m.floorAt (left n (r+1)) (tests η) 0

def varianceFee (η : ℝ) (e : ℕ) :=
  2*tolerance η*(m.avg e - m.avg (e/2^depth η)) + 18*tiny (depth η)

def overflowFee (η : ℝ) := (16+10*tolerance η*ceiling η)*tiny (depth η)

variable {R q} {B E : ℝ}

theorem advance (s : Schedule η n p) (hr : r < p)
    (hR : reads R (m.label s.toAccuracy r) (m.fits s.toAccuracy r))
    (j : Fin l) (hq : q j = m.floorZ η r) (hb : 2 ≤ B)
    (h : m.ready R q η (left n (r+1)) B E) :
    m.stage R q s.toAccuracy r (left n (r+1)) (m.floorZ η r) B 0
      (E + m.varianceFee η (left n (r+1))) := by
  let a := s.toAccuracy
  let e := left n (r+1)
  let g := m.label a r
  let z := m.floorZ η r
  let F (S) := z*m.miss z S
  obtain ⟨U,D,hu,hd,hplay,herr⟩ := h
  have hz : z ∈ Set.Icc (0:ℝ) 2 := m.price_mem _
  have hn (S) (hs : S ∈ slice (Fin n) e) : 0 ≤ Reset.loss g z U D F S := by
    unfold Reset.loss
    split
    · exact mul_nonneg hz.1 (m.miss_mem z S).1
    · exact le_max_right _ _
  have hf (S) (_ : S ∈ slice (Fin n) e) : z-m.V S ≤ F S := by
    unfold F
    linarith only [m.weak z S]
  have hP := m.play_reset hR j hplay
  rw [hq] at hP
  refine ⟨Reset.table g z U,Reset.loss g z U D F,?_,?_,hn,hP,?_⟩
  · intro S hs
    refine ⟨le_max_left ..,max_le (hz.2.trans hb) ?_⟩
    refine (expect_le_expect (s := Group.fiber g S) (g := fun _ ↦ B) ?_).trans_eq
      (expect_const (Group.ne ..) _)
    intro T hT
    exact (hu T (mem_slice.mpr ((Group.card_eq (Group.mem_fiber.mp hT)).trans
      (mem_slice.mp hs)))).2
  · intro S T hh
    unfold Reset.table
    rw [Group.project_eq U hh]
  · have he := s.positive hr
    have hv := m.boundary_variance he (left_le ..) (tests_ge η) a.tol.le (m.label_bands a r)
    refine (Reset.bound g m.V U D F _ a.tol.le hf hv).trans ?_
    have hcost : (𝔼 S ∈ slice (Fin n) e, F S^2) ≤ 4*tiny (depth η) :=
      (m.floor_loss he (left_le ..) ((by norm_num : (1:ℝ) ≤ 4).trans (tests_ge η))).trans
        (mul_le_mul_of_nonneg_left (exp_tiny a) (by norm_num))
    have hcost' := m.boundary_mean (L := depth η) (τ := tolerance η) he (left_le ..) (tests_eq η).ge
    unfold varianceFee
    linarith only [herr,hcost,hcost']

theorem inner (s : Schedule η n p)
    (hR : reads R (m.label s.toAccuracy r) (m.fits s.toAccuracy r))
    (ht : t < left n r) {u c c' : ℝ} (hu : 1 ≤ u) (hB : u ≤ ceiling η)
    (hw : c' ∈ Set.Icc (0:ℝ) 1) (hd : (c'-c)*(8*((t:ℝ)+1)+2) ≤ 1)
    (h : m.stage R q s.toAccuracy r t (m.floorZ η r) u c E) :
    m.stage R q s.toAccuracy r (t+1) (m.floorZ η r) (u + 1/((t:ℝ)+1)) c' E := by
  let a := s.toAccuracy
  let g := m.label a r
  obtain ⟨U,D,hU,hY,hD,hP,hH⟩ := h
  have hc : m.close g (m.floorZ η r) (ceiling η) (tolerance η) := by
    intro i j he x hx
    refine (m.label_close a r 0 a.deep i j he x hx).trans ?_
    rw [pow_zero,mul_one]
    exact div_le_self a.tol.le (by simp)
  refine ⟨m.next g U,m.debt g U D,m.next_range hu hU g,m.next_stable,
    fun S _ ↦ le_max_right ..,m.play_step hR (fun S ho i ↦ m.erase_fits a ho i) hY hD hP,?_⟩
  have hz : 0 ≤ m.floorZ η r := (m.price_mem _).1
  exact (m.risk_step (ht.trans_le (left_le ..)) hY hz a.tol.le hc
    (fun S hs ↦ ⟨(hU S hs).1,(hU S hs).2.trans hB⟩) hD hw hd).trans hH


/-- A full phase, including the entrance check. The extra variance
coefficient is zero at reset and increases linearly to 1/20. -/
theorem phase (s : Schedule η n p) (hr : r < p)
    (hR : reads R (m.label s.toAccuracy r) (m.fits s.toAccuracy r))
    (j : Fin l) (hq : q j = m.floorZ η r) (hb : 2 ≤ B) (hb' : B+1 ≤ ceiling η)
    (h : m.ready R q η (left n (r+1)) B E) :
    m.ready R q η (left n r) (B+1)
      (E + (m.varianceFee η (left n (r+1)) + overflowFee η)) := by
  classical
  let x := left n r
  let e := left n (r+1)
  let z := m.floorZ η r
  let a := s.toAccuracy
  let g := m.label a r
  have he : e = x/2 := half n r
  have hx : 2 ≤ x := s.active r hr
  have hp : (e:ℝ) < x := by exact_mod_cast (show e < x by omega)
  let w (k : ℕ) := ((k:ℝ)-e)/(20*((x:ℝ)-e))
  have hw (k : ℕ) (hk : e ≤ k) (hk' : k ≤ x) : w k ∈ Set.Icc (0:ℝ) 1 := by
    have hh : (e:ℝ) ≤ k := by exact_mod_cast hk
    have hh' : (k:ℝ) ≤ x := by exact_mod_cast hk'
    exact ⟨div_nonneg (by linarith) (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩
  let u (k : ℕ) := B+((k:ℝ)-e)/(e+1:ℝ)
  have hu (k : ℕ) (hk : e ≤ k) (hk' : k ≤ x) : u k ∈ Set.Icc 1 (B+1) := by
    have hh : (e:ℝ) ≤ k := by exact_mod_cast hk
    have hh' : (k:ℝ) ≤ 2*e+1 := by exact_mod_cast (show k ≤ 2*e+1 by omega)
    exact ⟨by unfold u;linarith [div_nonneg (sub_nonneg.mpr hh) (show (0:ℝ) ≤ e+1 by positivity)],add_le_add le_rfl ((div_le_one (by positivity)).mpr
        (by linarith))⟩
  have loop (k : ℕ) (hk : e ≤ k) (hk' : k ≤ x) : m.stage R q a r k z (u k) (w k)
      (E+m.varianceFee η e) := by
    induction k,hk using Nat.le_induction with
    | base =>
      rw [show u e = B by simp [u],show w e = 0 by simp [w]]
      exact m.advance s hr hR j hq hb h
    | succ k hk ih =>
      have h1 : k < x := hk'
      have hd : (w (k+1)-w k)*(8*((k:ℝ)+1)+2) ≤ 1 := by
        have hn : (k:ℝ)+1 ≤ x := by exact_mod_cast hk'
        have hl : 2*(e:ℝ) ≤ x := by exact_mod_cast (show 2*e ≤ x by omega)
        unfold w
        rw [← sub_div,div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < 20*((x:ℝ)-e))]
        push_cast
        linarith only [hn,hl,Nat.cast_nonneg (α := ℝ) k]
      have hy := hu k hk h1.le
      have hf := m.inner s hR h1 hy.1 (hy.2.trans hb') (hw _ (by omega) hk') hd (ih h1.le)
      obtain ⟨U,D,hU,hY,hD,hP,hH⟩ := hf
      refine ⟨U,D,fun S hs ↦ ⟨(hU _ hs).1,(hU _ hs).2.trans ?_⟩,hY,hD,hP,hH⟩
      have hk'' : (e:ℝ) ≤ k := by exact_mod_cast hk
      have hh : 1/((k:ℝ)+1) ≤ 1/((e:ℝ)+1) := by gcongr
      unfold u
      push_cast
      linarith only [hh,show ((k:ℝ)+1-e)/(e+1:ℝ) =
        ((k:ℝ)-e)/(e+1:ℝ)+1/(e+1:ℝ) by ring]
  have hl := loop x (by omega) le_rfl
  rw [show w x = 1/20 by unfold w; have h' := sub_pos.mpr hp;field_simp] at hl
  obtain ⟨U,D,hU,hY,hD,hP,hH⟩ := hl
  have hB (S) (hs : S ∈ slice (Fin n) x) := (hU _ hs).2.trans (hu x (by omega) le_rfl).2
  have hz : 0 ≤ z := (m.price_mem _).1
  refine ⟨_,D,?_,hD,m.play_cap hD hP,?_⟩
  · intro S hs
    split
    · exact ⟨hz.trans (hU _ hs).1,hB _ hs⟩
    · exact ⟨le_rfl,by linarith⟩
  · have h0 : 0 ≤ ceiling η := by linarith
    refine (truncate (c := 1/20) (V := m.V) (Y := D) a.tol.le h0
      (fun S _ ↦ ⟨(m.val_mem S).1,(m.val_mem S).2.trans (by norm_num)⟩)
      (fun S hs ↦ (hB _ hs).trans hb') _ (m.rare a s hr)).trans ?_
    rw [← add_assoc]
    exact add_le_add hH le_rfl

end Market

end Phase

end ProphetSeparation.Online

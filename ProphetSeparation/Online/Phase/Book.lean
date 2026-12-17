module

public import ProphetSeparation.Online.Phase.Layout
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


open Flags
variable {n b l : ℕ}

abbrev Key (b : ℕ) := Fin (2^b)
abbrev Tag (l : ℕ) := Option (Fin l)
abbrev Menu (n l : ℕ) := (Fin n → ℝ) ⊕ Fin l
abbrev Book (n b l : ℕ) := ℕ → Key b → Menu n l

namespace Market

variable (m : Market n) (R : Record (Fin n) b) (q : Fin l → ℝ)

def accepted (a : Menu n l) (i : Fin n) (x : ℝ) : Prop :=
  match a with
  | .inl f => f i * m.o < x
  | .inr j => q j * m.o ≤ x

def mode (a : Menu n l) : Tag l :=
  match a with
  | .inl _ => none
  | .inr j => some j

def menu (B : Book n b l) (t : ℕ) (k : Key b) (d : Tag l) : Menu n l :=
  match d with
  | none => B t k
  | some j => .inr j

open scoped Classical in
def run (B : Book n b l) : ℕ → Finset (Fin n) → Tag l → ℝ
  | 0, _, _ => 0
  | t+1, S, d =>
    let a := menu B (t+1) (R.key S) d
    𝔼 i ∈ S, (m.I i).mean (fun v ↦ if m.accepted q a i v then v
      else run B t (S.erase i) (mode a))

def earn (B : Book n b l) (t : ℕ) (S : Finset (Fin n)) :=
  m.run R q B t S none / m.o

variable {R q} {t : ℕ} {S : Finset (Fin n)} {B C : Book n b l}

theorem run_nn (B : Book n b l) (t S d) : 0 ≤ m.run R q B t S d := by
  induction t generalizing S d with
  | zero => exact le_rfl
  | succ t ih =>
    rw [run]
    exact expect_nonneg fun i _ ↦ sum_nonneg fun v hv ↦
      mul_nonneg ((m.I i).mass_nonneg _ hv) (by dsimp; split;exact (m.I i).value_nonneg v hv;apply ih)

theorem run_same (h : ∀ k ≤ t, B k = C k) (S d) :
    m.run R q B t S d = m.run R q C t S d := by
  induction t generalizing S d with
  | zero => rfl
  | succ t ih =>
    have he : ∀ k ≤ t, B k = C k := fun k hk ↦ h k (by omega)
    rw [run,run]
    have hm : menu B (t+1) (R.key S) d = menu C (t+1) (R.key S) d := by
      cases d <;> simp [menu,h _ le_rfl]
    rw [hm]
    simp only [ih he]

theorem choose_price (j : Fin l) (hS : S.card = t)
    {d : Tag l} (he : menu B t (R.key S) d = .inr j) :
    q j * (1-m.miss (q j) S)*m.o ≤ m.run R q B t S d := by
  classical
  induction t generalizing d S with
  | zero =>
    rw [card_eq_zero.mp hS];simp [miss,run]
  | succ t ih =>
    have hn : S.Nonempty := card_pos.mp (by omega)
    rw [run,← expect_const hn (q j*(1-m.miss (q j) S)*m.o)]
    simp only [he,accepted,mode]
    refine expect_le_expect fun i hi ↦ ?_
    rw [miss,← mul_prod_erase _ _ hi,mul_right_comm]
    change q j*m.o*(1-(1-qual (m.I i) (q j*m.o))*m.miss (q j) (S.erase i)) ≤ _
    rw [weak_pay]
    refine sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left ?_ ((m.I i).mass_nonneg _ hv)
    dsimp
    split
    next h => exact h
    next =>
      rw [mul_right_comm]
      exact ih (S := S.erase i) (d := some j) (by rw [card_erase_of_mem hi,hS];simp) rfl

theorem floor_run (j : Fin l) (hS : S.card = t) (he : B t (R.key S) = .inr j) :
    q j*(1-m.miss (q j) S) ≤ m.earn R q B t S :=
  (le_div_iff₀ m.pos).mpr (m.choose_price (R := R) (B := B) (d := none) j hS he)

theorem row {f : Fin n → ℝ} (he : B (t+1) (R.key S) = .inl f) :
    m.earn R q B (t+1) S = 𝔼 i ∈ S, (m.step i (f i) +
      pass (m.I i) (f i*m.o) * (m.earn R q B t (S.erase i) - f i)) := by
  classical
  unfold earn
  rw [run]
  simp only [menu,he,mode,accepted]
  rw [expect_div]
  refine expect_congr rfl fun i _ ↦ ?_
  rw [step_eq]
  change (m.I i).mean (fun v ↦ if f i*m.o < v then v else m.run R q B t (S.erase i) none) /
    m.o = _
  rw [← test_mean,T,← max_pay]
  have h : 0 < m.o := m.pos
  field_simp;ring

/-- A single read-only book works simultaneously on all sets passing
the entrance test. Only its key is stored between ranks. -/
def realizes (R : Record (Fin n) b) (q : Fin l → ℝ)
    (ok : Finset (Fin n) → Prop) (t : ℕ) (U D : Finset (Fin n) → ℝ) :=
  ∃ B : Book n b l, ∀ S ∈ slice (Fin n) t, ok S →
    U S - D S ≤ m.earn R q B t S


theorem agree (h : ∀ k < t, B k = C k) (he : B t (R.key S) = C t (R.key S)) :
    m.earn R q B t S = m.earn R q C t S := by
  cases t with
  | zero => rfl
  | succ t =>
    unfold earn
    have hm : menu B (t+1) (R.key S) none = menu C (t+1) (R.key S) none := he
    rw [run,run,hm]
    simp only [m.run_same (t := t) (fun k hk ↦ h k (by omega))]

variable {η : ℝ} {g : Fin n → Label η}

variable {U D : Finset (Fin n) → ℝ} {ok : Finset (Fin n) → Prop}

def reads (R : Record (Fin n) b) (g : Fin n → Label η) (ok : Finset (Fin n) → Prop) :=
  ∀ {S T : Finset (Fin n)}, S.card = T.card → R.key S = R.key T →
    (ok S ↔ ok T) ∧ (ok S → Sparse.counts g S = Sparse.counts g T)

private theorem decode {f : Finset (Fin n) → Fin n → ℝ}
    (h : ∀ {S T : Finset (Fin n)} {i}, S.card = t → T.card = t → i ∈ S → i ∈ T →
      R.key S = R.key T → ok S → ok T → f S i = f T i) :
    ∃ z : Key b → Fin n → ℝ, ∀ S ∈ slice (Fin n) t, ok S → ∀ i ∈ S,
      z (R.key S) i = f S i := by
  classical
  let P k i (S : Finset (Fin n)) := S.card = t ∧ i ∈ S ∧ R.key S = k ∧ ok S
  refine ⟨fun k i ↦ f (Classical.epsilon (P k i)) i,?_⟩
  intro S hs ho i hi
  obtain ⟨ha,hb,hc,hd⟩ := Classical.epsilon_spec
    (show ∃ A, P (R.key S) i A from ⟨S,mem_slice.mp hs,hi,rfl,ho⟩)
  exact h ha (mem_slice.mp hs) hb hi hc hd ho

theorem play_step (hr : reads R g ok) (ho : ∀ S, ok S → ∀ i, ok (S.erase i))
    (hy : stable g U) (hn : ∀ S ∈ slice (Fin n) t, 0 ≤ D S)
    (h : m.realizes R q ok t U D) :
    m.realizes R q ok (t+1) (m.next g U) (m.debt g U D) := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨f,hf⟩ := decode (R := R) (t := t+1) (ok := ok) (f := liftChild U)
    (fun hS hT hi hj he hok _ ↦ hy (Group.erase
      ((hr (hS.trans hT.symm) he).2 hok) hi hj rfl))
  let C := Function.update B (t+1) (fun k ↦ Sum.inl (f k))
  refine ⟨C,fun S hs hok ↦ ?_⟩
  have hc : C (t+1) (R.key S) = Sum.inl (f (R.key S)) := by simp [C]
  rw [m.row hc,debt]
  refine (sub_le_sub_left (le_max_left ..) _).trans ?_
  rw [resid,show m.next g U S - (down (liftChild D) S - (m.bell U S - m.next g U S)) =
    m.bell U S - down (liftChild D) S by ring,bell,down,down,← expect_sub_distrib]
  refine expect_le_expect fun i hi ↦ ?_
  have ht : S.erase i ∈ slice (Fin n) t := by
    rw [mem_slice,card_erase_of_mem hi,mem_slice.mp hs];simp
  have hw := hB _ ht (ho _ hok i)
  have he : m.earn R q C t (S.erase i) = m.earn R q B t (S.erase i) := by
    unfold earn
    rw [m.run_same (C := B) (fun k hk ↦ Function.update_of_ne (by omega) _ _)]
  rw [hf S hs hok i hi,liftChild,liftChild,update,he]
  have hp := pass_mem (m.I i) (U (S.erase i)*m.o)
  linarith only [mul_le_mul_of_nonneg_left hw hp.1,mul_le_of_le_one_left (hn _ ht) hp.2]

theorem play_reset (hr : reads R g ok) (j : Fin l)
    (h : m.realizes R q (fun _ ↦ True) t U D) :
    m.realizes R q ok t (Reset.table g (q j) U)
      (Reset.loss g (q j) U D (fun S ↦ q j*m.miss (q j) S)) := by
  classical
  obtain ⟨B,hB⟩ := h
  let P k (S : Finset (Fin n)) := S.card = t ∧ R.key S = k ∧ ok S
  let z k := Group.project g U (Classical.epsilon (P k))
  let C := Function.update B t (fun k ↦ if z k < q j then Sum.inr j else B t k)
  refine ⟨C,fun S hs hok ↦ ?_⟩
  obtain ⟨ht,hk,_⟩ := Classical.epsilon_spec
    (show ∃ A, P (R.key S) A from ⟨S,mem_slice.mp hs,rfl,hok⟩)
  have hz : z (R.key S) = Group.project g U S :=
    (Group.project_eq U ((hr ((mem_slice.mp hs).trans ht.symm) hk.symm).2 hok)).symm
  unfold Reset.table Reset.loss
  split
  next h =>
    have hc : C t (R.key S) = Sum.inr j := by simp [C,hz,h]
    rw [max_eq_left h.le]
    exact (le_of_eq (by ring)).trans (m.floor_run j (mem_slice.mp hs) hc)
  next h =>
    have hc : C t (R.key S) = B t (R.key S) := by simp [C,hz,h]
    rw [max_eq_right (le_of_not_gt h),m.agree (fun k hk ↦ Function.update_of_ne hk.ne _ _) hc]
    exact le_trans (by linarith only [le_max_left (D S + (Group.project g U S - U S)) 0]) (hB S hs trivial)

theorem play_cap [DecidablePred ok] (hn : ∀ S ∈ slice (Fin n) t, 0 ≤ D S)
    (h : m.realizes R q ok t U D) :
    m.realizes R q (fun _ ↦ True) t (fun S ↦ if ok S then U S else 0) D := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,fun S hs _ ↦ ?_⟩
  dsimp only
  split
  next h => exact hB S hs h
  next => exact (sub_nonpos.mpr (hn _ hs)).trans (div_nonneg (m.run_nn ..) m.pos.le)

end Market

end Phase

end ProphetSeparation.Online

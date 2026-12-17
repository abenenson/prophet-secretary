module

public import ProphetSeparation.Online.Table
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace ProphetSeparation.Online
open Finset

open Flags

open WidthBarrier

variable {n r : ℕ} {c : Fin n → Fin r} {A B : Finset (Fin n)}

theorem counts_size (c : Fin n → Fin r) (S : Finset (Fin n)) :
    S.card = ∑ j, counts c S j :=
  card_eq_sum_card_fiberwise (f := c) fun _ _ ↦ mem_univ _

theorem equal_size (h : counts c A = counts c B) : A.card = B.card := by
  rw [counts_size c,counts_size c B,h]

theorem counts_delete (h : counts c A = counts c B) {i j : Fin n}
    (hi : i ∈ A) (hj : j ∈ B) (he : c i = c j) :
    counts c (A.erase i) = counts c (B.erase j) := by
  funext a
  have ha := congrFun h a
  unfold counts at *
  rw [filter_erase,filter_erase]
  by_cases hx : c j = a
  · rw [card_erase_of_mem (mem_filter.mpr ⟨hi,he.trans hx⟩),
      card_erase_of_mem (mem_filter.mpr ⟨hj,hx⟩),ha]
  · simp [erase_eq_of_notMem,he,hx,ha]

private theorem grouped (h : counts c A = counts c B) (f g : Fin n → ℝ)
    (he : ∀ i ∈ A, ∀ j ∈ B, c i = c j → f i = g j) :
    ∑ i ∈ A, f i = ∑ j ∈ B, g j := by
  rw [← sum_fiberwise A c,← sum_fiberwise B c]
  refine sum_congr rfl fun a _ ↦ ?_
  let X := A.filter fun i ↦ c i = a
  let Y := B.filter fun j ↦ c j = a
  have hxy : X.card = Y.card := congrFun h a
  let e : X ≃ Y := Fintype.equivOfCardEq (by simpa using hxy)
  rw [← sum_attach X,← sum_attach Y]
  apply Fintype.sum_equiv e
  intro i
  obtain ⟨hi,hci⟩ := mem_filter.mp i.property
  obtain ⟨hj,hcj⟩ := mem_filter.mp (e i).property
  exact he _ hi _ hj (hci.trans hcj.symm)

theorem Market.symmetric (m : Market n)
    (hc : ∀ i j, c i = c j → (General.embed m.I).law i = (General.embed m.I).law j)
    (h : counts c A = counts c B) (l : ℕ) : m.W A l = m.W B l := by
  suffices ∀ t : ℕ, ∀ X Y, counts c X = counts c Y → m.aux t X = m.aux t Y by
    rw [W,W,equal_size h]; exact this _ _ _ h
  intro t
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro X Y he
    rw [aux,aux,ih X Y he,equal_size he]
    congr 2
    apply grouped he
    intro i hi j hj hij
    rw [ih _ _ (counts_delete he hi hj hij)]
    exact same_mean (hc i j hij) _

/-- No register ever needs the count of an unflagged law. -/
theorem Market.counters (m : Market n)
    (hc : ∀ i j, c i = c j → (General.embed m.I).law i = (General.embed m.I).law j)
    {k : ℕ} (K : Finset (Fin n)) (hk : K.card ≤ k) (b : ℕ) (t : ℝ) :
    ∃ C : Controller n 0 (2 ^ (r * Nat.clog 2 (k+1))), C.dateFree ∧
      C.reward (General.embed m.I) none =
        General.reward (General.embed m.I) (m.rule K hk b t).policy := by
  apply counter_implementation _ (m.legal hk b t) K hk c
  intro h g i hl _ _ he
  have hK (S : Finset (Fin n)) : K \ (K \ S) = K ∩ S := by ext; simp
  funext v
  simp only [Rule.policy,rule,hl,hK,equal_size he,m.symmetric hc he]

/-- The last counter is inferred from rank. Even for a single common
law no writable state beyond the initial state is necessary. -/
theorem exact_counts (I : General.Instance n) (hr : LawTypes r I) :
    ∃ C : Controller n 0 (2 ^ ((r-1)*Nat.clog 2 (n+1))), C.dateFree ∧
      C.reward I none = General.online I := by
  cases r with
  | zero => simpa using optimal_counters I hr
  | succ r =>
    obtain ⟨c,hc⟩ := hr
    have hc' : Fintype.card (Fin r → Fin (n+1)) ≤
        Fintype.card (Fin (2 ^ (r * Nat.clog 2 (n+1)))) := by
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,mul_comm,pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc'
    let short (S : Finset (Fin n)) (j : Fin r) : Fin (n+1) :=
      ⟨counts c S j.castSucc, Nat.lt_succ_of_le
        ((card_filter_le _ _).trans ((card_le_univ _).trans_eq (Fintype.card_fin n)))⟩
    rw [← General.optimal_reward]
    apply coded_policy I (General.optimal_admissible I) (fun S ↦ e (short S))
    intro h g i _ hs hi hj hcode
    have hpart (j : Fin r) :
        counts c (remaining h) j.castSucc = counts c (remaining g) j.castSucc :=
      congrArg Fin.val (congrFun (e.injective hcode) j)
    have hall : counts c (remaining h) = counts c (remaining g) := by
      funext j
      refine Fin.lastCases ?_ hpart j
      rw [counts_size c,counts_size c (remaining g),Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc] at hs
      simp only [hpart,add_right_inj] at hs
      exact hs
    have he := counts_delete hall hi hj rfl
    refine ⟨?_,congrArg e ?_⟩
    · funext v
      simp only [General.optimal,equal_size he,bellman_counts I hc _ he]
    · funext j
      exact Fin.ext (congrFun he j.castSucc)

end ProphetSeparation.Online

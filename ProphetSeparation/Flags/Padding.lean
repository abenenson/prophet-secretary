module

public import ProphetSeparation.Flags.Schedule
import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A fixed table on the original identities

Use at least one dummy to keep the comparison pool nonempty even when
all original labels are designated.
-/

@[expose] public noncomputable section
namespace ProphetSeparation.Flags
open Finset MeasureTheory

variable {n k : ℕ} (I : Instance n) (K : Finset (Fin n))

def padded (d : ℕ) : Board (n+(d+1)) where
  A := Function.extend (Fin.castAddEmb (d+1)) I (fun _ ↦ blank)
  R := univ.map (Fin.castAddEmb (d+1))
  K := K.map (Fin.castAddEmb (d+1))
  subset := map_subset_map.mpr (subset_univ K)
  dummy := by
    intro i hi
    apply Function.extend_apply'
    rintro ⟨j,rfl⟩
    exact hi (mem_map_of_mem _ (mem_univ _))
  positive := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_map]
    have := card_le_univ K
    rw [Fintype.card_fin] at this
    omega

/-- Position selects the padded clock from a fixed schedule. Only flags
of designated labels determine the retained identities in the continuation. -/
def scheduled (hK : K.card ≤ k) (d : ℕ) (σ : ℕ → ℕ) : Rule n k :=
  ⟨K,hK,fun r F i v ↦ decide ((padded I K d).V (σ r - 1)
    (((K \ F).erase i).map (Fin.castAddEmb (d+1))) < v)⟩

theorem real_law (d : ℕ) (i : Fin n) :
    (padded I K d).A (Fin.castAddEmb (d+1) i) = I i :=
  (Fin.castAddEmb (d+1)).injective.extend_apply I (fun _ ↦ blank) i

theorem pool_size (d : ℕ) :
    (padded I K d).L.card = n+(d+1)-K.card := by
  rw [Board.L, card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  exact congrArg (_ - ·) (card_map _)

def errorCost : ℝ :=
  ∑ i ∈ univ \ K, (↑((univ \ K).card-1) : ℝ) * ((I i).mean id / 2)

theorem cost_eq (d : ℕ) : (padded I K d).cost = errorCost I K := by
  have he : (padded I K d).U = (univ \ K).map (Fin.castAddEmb (d+1)) :=
    (map_sdiff _ _).symm
  rw [Board.cost, he, sum_map, card_map]
  exact sum_congr rfl fun i _ ↦ by rw [real_law]

theorem proxy_eq (d : ℕ) :
    proxy (padded I K d).A (padded I K d).K = proxy I K := by
  let b := padded I K d
  let e : Fin n ↪ Fin (n+(d+1)) := Fin.castAddEmb (d+1)
  apply setIntegral_congr_fun measurableSet_Ici
  intro y hy
  have hK : (∏ i ∈ b.K, (1-tail (b.A i) y)) = ∏ i ∈ K, (1-tail (I i) y) := by
    change (∏ i ∈ K.map e, (1-tail (b.A i) y)) = _
    rw [prod_map]
    exact prod_congr rfl fun i _ ↦ by rw [show b.A (e i) = I i from real_law I K d i]
  have hU : (∑ i ∈ b.L, tail (b.A i) y) = ∑ i ∈ univ \ K, tail (I i) y := by
    have hu : b.U ⊆ b.L := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
    have he : b.U = (univ \ K).map e := (map_sdiff _ _).symm
    rw [← sum_subset hu, he, sum_map]
    · exact sum_congr rfl fun i _ ↦ by rw [show b.A (e i) = I i from real_law I K d i]
    · intro i hi hn
      have hr : i ∉ b.R := fun h ↦ hn (mem_sdiff.mpr ⟨h,(mem_sdiff.mp hi).2⟩)
      simp [b.dummy i hr,tail,not_lt.mpr (show 0 ≤ y from hy)]
  change 1 - (∏ i ∈ b.K, (1-tail (b.A i) y)) * Real.exp (-(∑ i ∈ b.L, tail (b.A i) y)) = _
  rw [hK,hU]

theorem play_scheduled (hK : K.card ≤ k) (d : ℕ) (σ : ℕ → ℕ) (r : ℕ) (h : History n) :
    play I (scheduled I K hK d σ).policy r (remaining h) h =
      (padded I K d).run (fun j ↦ σ (h.length+j)) r
        ((remaining h).map (Fin.castAddEmb (d+1))) := by
  let b := padded I K d
  let e : Fin n ↪ Fin (n+(d+1)) := Fin.castAddEmb (d+1)
  induction r generalizing h with
  | zero => rfl
  | succ r ih =>
    rw [play,nextMean,Board.run,Board.advance,Board.realSum,card_map,sum_map]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    have ht : ((K \ (K \ remaining h)).erase i).map e =
        (((remaining h).map e ∩ b.K).erase (e i)) := by
      have he : K \ (K \ remaining h) = remaining h ∩ K := by ext; simp; tauto
      rw [he,map_erase,map_inter]; rfl
    rw [Board.cash,Board.gate,test_mean,real_law]
    refine sum_congr rfl fun v _ ↦ ?_
    have hσ : (fun j ↦ σ (((i,v)::h).length+j)) = (fun j ↦ σ (h.length+(j+1))) := by
      funext j
      simp only [List.length_cons]
      exact congrArg σ (by omega)
    have hplay := ih ((i,v)::h)
    rw [hσ,remaining,map_erase] at hplay
    dsimp only
    rw [hplay]
    simp only [Rule.policy,scheduled,decide_eq_true_eq,Board.quote,Nat.add_zero]
    rw [ht]
    rfl

theorem reward_scheduled (hK : K.card ≤ k) (d : ℕ) (σ : ℕ → ℕ) :
    reward I (scheduled I K hK d σ).policy =
      (padded I K d).run σ (padded I K d).R.card (padded I K d).R := by
  change play I _ n (remaining []) [] = _
  rw [play_scheduled]
  have hc : (padded I K d).R.card = n := by simp [padded]
  rw [hc]
  simp only [List.length_nil, zero_add, remaining]
  rfl

theorem c_nn : 0 ≤ c_adaptive := by
  rw [c_adaptive_eq_c_finite]
  exact le_c_finite fun _ J ↦ by rw [zero_mul]; exact online_nonneg J

/-- Transfer for each finite padding length, with an error numerator
independent of that length. -/
theorem padding_bound (hK : K.card ≤ k) (d : ℕ) :
    ∃ σ, (↑(n+(d+1)-K.card) : ℝ) *
      (c_adaptive * proxy I K - reward I (scheduled I K hK d σ).policy) ≤ errorCost I K := by
  let b := padded I K d
  obtain ⟨σ,hσ⟩ := b.schedule
  have hC : c_adaptive * proxy I K ≤ online b.compare := by
    rw [← proxy_eq I K d]
    refine (mul_le_mul_of_nonneg_left b.dominates c_nn).trans ?_
    rcases le_or_gt (prophet b.compare) 0 with hp|hp
    · exact (mul_nonpos_of_nonneg_of_nonpos c_nn hp).trans (online_nonneg _)
    rw [c_adaptive_eq_c_finite]
    exact (le_div_iff₀ hp).mp (c_finite_le _ (by omega) hp)
  refine ⟨σ,?_⟩
  rw [reward_scheduled, ← pool_size I K d, ← cost_eq I K d]
  have he := mul_le_mul_of_nonneg_left (sub_le_sub hC hσ) (Nat.cast_nonneg b.L.card (α := ℝ))
  exact he.trans (by rw [← neg_sub, mul_neg]; exact neg_le.mp b.comparison)

end ProphetSeparation.Flags

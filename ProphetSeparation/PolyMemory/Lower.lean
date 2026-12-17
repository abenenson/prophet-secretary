module

public import ProphetSeparation.PolyMemory.Construction
public import ProphetSeparation.PolyMemory.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Memory lower bound by balanced queries

A common prefix supplies one bounded message to every query. Summing over
the query events and retaining the planted probe loss gives an absolute gap.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.PolyMemory

open Finset WidthBarrier Real
open scoped BigOperators

variable {n k m L t z S : ℕ}

namespace Design

variable (B : Design n k m L t z)

/-- Internal estimates for the finite counting argument. The proof of
`rank_only_lower` derives all these inequalities via `budget_ok`. -/
structure Budget (k m L S : ℕ) (α q : ℝ) : Prop where
  alpha : 0 < α
  small : α ≤ 1/8
  tol : 0 < q
  quarter : q < 1/4
  entropy : binEntropy q < (α/12) * log 2 / 8
  active : 4 ≤ (α/12)*(α*m/24)
  size : (Fintype.card (Fin S × Advice k m L) : ℝ) ≤
    ((L:ℝ)+1)^((α/12)*(α*m/24)/4)

/-- Total probe loss across rows on a good exposure. -/
def cutLoss (k m L : ℕ) (α q : ℝ) :=
  q * (α*m/24) / 2 * (mesh k m L / (m * (R k m L+1) : ℝ))

/-- Regret lower bound including the planting, activity and query factors. -/
def gap (k m L t : ℕ) (α q : ℝ) :=
  α/12 * ((1-α)^t / (((2*t : ℕ)+1 : ℝ) * Nat.choose (2*t) t)) * cutLoss k m L α q / 2

private lemma post_valid (pre mid post : List (Fin n))
    (h : pre ++ mid ++ (B.probe :: post) ∈ orders univ) :
    B.probe ∉ post.toFinset ∧ post.toFinset.card = post.length ∧
      pre.length + mid.length + (post.length + 1) = n := by
  obtain ⟨hn,ht⟩ := mem_orders.mp h
  have hc := List.toFinset_card_of_nodup hn
  rw [ht,card_univ,Fintype.card_fin,List.length_append,List.length_append,List.length_cons] at hc
  have hpost := List.nodup_cons.mp (List.Nodup.of_append_right hn)
  exact ⟨by simpa using hpost.1,List.toFinset_card_of_nodup hpost.2,hc.symm⟩

variable {α q : ℝ}

private lemma skeleton (M : Machine n S) (hb : Budget k m L S α q)
    (A : Finset (Fin m)) (useful : Fin m → Finset (Fin L)) (shift : Fin m → ℕ)
    (pre : Bits m L → List (Fin n)) (mid : Fin m → List (Fin n))
    (post : Bits m L → Fin m → List (Fin n))
    (ha : α*m/24 ≤ A.card) (hu : ∀ i ∈ A, α*L/6 ≤ (useful i).card)
    (hlen : ∀ w w', (pre w).length = (pre w').length)
    (ho : ∀ w i, pre w ++ mid i ++ (B.probe :: post w i) ∈ orders univ)
    (hw : ∀ w i, (post w i).toFinset ∩ B.anchors = B.row i)
    (hc : ∀ w i j, (univ.filter fun l : Fin L ↦ B.pair (j,l,true) ∈ post w i).card =
      hidden useful shift w j) :
    cutLoss k m L α q ≤ 𝔼 w, ∑ i,
      probeScore B.game M B.probe 0 M.init (pre w ++ mid i ++ (B.probe :: post w i)) := by
  let T := fun w i ↦ (post w i).toFinset
  let v := fun w i ↦ bellman B.game (T w i).card (T w i)
  let a := fun w ↦ B.advice (T w ⟨0,B.hm⟩)
  let msg := fun w ↦ zeroRun M 0 M.init (pre w)
  let act := fun y i ↦ cutAction M B.probe (pre (fun _ ↦ ∅)).length (mid i) y
  have he (w i) := B.post_valid _ _ _ (ho w i)
  have count (w i j) : (B.band (T w i) j).card = hidden useful shift w j := by
    rw [B.band_count]
    simpa [T] using hc w i j
  have common (w i) : B.advice (T w i) = a w :=
    B.advice_eq fun j ↦ (count w i j).trans (count w _ j).symm
  have hs (w w' : Bits m L) (i : Fin m) (h : a w = a w')
      (hhi : ∀ j, i < j → hidden useful shift w j = hidden useful shift w' j)
      (hlt : hidden useful shift w i < hidden useful shift w' i) :
      v w i + 40*mesh k m L ≤ v w' i := by
    refine B.separated_query i ?_ (he w i).1 (he w' i).1 (hw w i) (hw w' i)
      ((common w i).trans (h.trans (common w' i).symm)) ?_ ?_
    · rw [(he w i).2.1,(he w' i).2.1]
      have h1 := (he w i).2.2
      have h2 := (he w' i).2.2
      have h3 := hlen w w'
      omega
    · exact fun j hj ↦ by rw [count,count,hhi j hj]
    · rwa [count,count]
  have hp := hb.alpha
  have hq := hb.tol
  have hg : 0 < α/12 := by positivity
  have hm := mesh_pos B.hk B.hm B.hL
  have hga := mul_le_mul_of_nonneg_left ha hg.le
  have hd := hb.size.trans (Real.rpow_le_rpow_of_exponent_le
    (by simp : 1 ≤ (L:ℝ)+1) (div_le_div_of_nonneg_right hga (by norm_num : (0:ℝ) ≤ 4)))
  have hcost := common_cut A useful shift hg (by linarith [hb.small]) B.hL (hb.active.trans hga)
    (fun i hi ↦ by linarith [hu i hi]) hb.tol hb.quarter hb.entropy hd msg act a v hm B.x
    B.probeLaw (R := R k m L) B.probe_mean
    (fun w i ↦ B.price_in_row i (he w i).1 (hw w i)) hs
  refine le_trans ?_ (hcost.trans_eq ?_)
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha hq.le) (by norm_num)) (by positivity)
  refine expect_congr rfl fun w _ ↦ sum_congr rfl fun i _ ↦ ?_
  rw [score_cut B.game M _ _ _ _ (ho w i),
    show B.game B.probe = B.probeLaw from by simp [game,probe],
    ← (he w i).2.1, hlen w (fun _ ↦ ∅)]

theorem finite_regret (hb : Budget k m L S α q) (C : Controller n 0 S) :
    gap k m L t α q ≤ General.online (General.embed B.game) -
      C.reward (General.embed B.game) none := by
  refine regret_of_planted B.game C B.probe (fun _ hi ↦ (B.off_probe hi).1) B.all_zero ?_
  intro D
  rw [planted_orders _ _ _ _ _ (by simp), gap, mul_div_cancel₀ _ two_ne_zero]
  have ha : B.anchors.card = 2*t := by simpa [anchors] using B.even
  have hq := hb.tol
  have hp := hb.alpha
  have hm := mesh_pos B.hk B.hm B.hL
  exact tagged_cut B.hm B.hL B.ht B.probe B.anchors ha B.probe_out B.pair B.pair_out
    B.row (fun i ↦ mem_powersetCard.mpr ⟨B.row_sub i,by simp [row,B.size]⟩)
    B.row_inj hb.alpha hb.small (H := cutLoss k m L α q) (by unfold cutLoss; positivity)
    _ (fun _ _ ↦ probeScore_nonneg ..) (B.skeleton D hb)

open Filter

private lemma logTwo : 0 < log 2 := log_pos (by norm_num)

private lemma choose_row (hm : 512 ≤ m) :
    ∃ t : ℕ, 0 < t ∧ m ≤ (2*t).choose t ∧ M (2*t) ≤ 4*(2*t)*m ∧
      (t:ℝ)*log 2 ≤ 2*log m := by
  have ex : ∃ t, m ≤ Nat.centralBinom t := ⟨m,Nat.centralBinom_strictMono.id_le m⟩
  let t := Nat.find ex
  have ht : m ≤ Nat.centralBinom t := Nat.find_spec ex
  have ht5 : 5 ≤ t := by
    by_contra! h
    have hc := ht.trans ((Nat.centralBinom_le_four_pow t).trans
      (pow_le_pow_right₀ (by decide : 1 ≤ (4:ℕ)) (show t ≤ 4 by omega)))
    omega
  have hpre : Nat.centralBinom (t-1) < m :=
    lt_of_not_ge (Nat.find_min ex (show t-1 < t by omega))
  have hpow : 4^t ≤ 4*t*m := by
    calc
      _ = 4 * 4^(t-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      _ ≤ 4 * ((t-1) * Nat.centralBinom (t-1)) :=
        Nat.mul_le_mul_left _ (Nat.four_pow_lt_mul_centralBinom _ (by omega)).le
      _ ≤ _ := by rw [mul_assoc]; gcongr; omega
  refine ⟨t,by omega,ht,?_,?_⟩
  · rw [M,pow_mul,show (2:ℕ)^2 = 4 by decide]
    exact hpow.trans (by gcongr; omega)
  have htwo : 2^t ≤ 4*m := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^t)
    rw [← mul_pow]
    exact hpow.trans (by rw [mul_right_comm]; gcongr; exact Nat.lt_two_pow_self.le)
  have hr : (2:ℝ)^t ≤ 4*m := by exact_mod_cast htwo
  have hl := log_le_log (by positivity) hr
  have h4 : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
  rw [log_pow,log_mul (by norm_num) (by linarith)] at hl
  linarith [log_le_log (by norm_num) h4]

private lemma log_small {d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    ∀ᶠ m : ℕ in atTop, d * log m ≤ (m : ℝ)^r := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop hr).bound (inv_pos.mpr hd))] with m h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ) ≤ (m:ℝ)^r)]
    at h
  exact (le_inv_mul_iff₀ hd).mp ((le_abs_self _).trans h)

private lemma choose_alpha {σ : ℝ} (hs : 0 < σ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1/8 ∧ -(σ * log 2) / 2 ≤ log (1-α) := by
  let a := min (1/8) (σ * log 2 / 4)
  have h2 := logTwo
  have ha : 0 < a := by unfold a; positivity
  have hl : a ≤ 1/8 := min_le_left ..
  refine ⟨a,ha,hl,?_⟩
  have hp : 0 < 1-a := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  have hu : (1-a)⁻¹ ≤ 1 + 2*a := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith
  linarith [show a ≤ σ * log 2 / 4 from min_le_right ..]

private def bits (α : ℝ) := (α/12)*α/192

private lemma log_advice (hm : 4000000 ≤ m) (hk : k ≤ m)
    (hM : M k ≤ 4*k*m) (L : ℕ) :
    log (Fintype.card (Advice k m L)) ≤ 6 * log m + 2 * log ((L:ℝ)+1) := by
  have hp : 0 < m := by omega
  have hQ : Q k ≤ m^4 := by
    calc
      _ ≤ 10^6*m*(4*m*m) := by
        unfold Q
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) (hM.trans (by gcongr))
      _ = 4000000*m^3 := by ring
      _ ≤ m*m^3 := Nat.mul_le_mul_right _ hm
      _ = _ := by ring
  have hc : Fintype.card (Advice k m L) ≤ m^6 * (L+1)^2 := by
    simp only [Advice,Fintype.card_prod,Fintype.card_fin]
    calc
      _ ≤ (m*(L+1)) * (m^4*m*(L+1)) := by
        rw [mul_add m L, mul_add (m^4*m) L, mul_one,mul_one]
        exact Nat.mul_le_mul (Nat.add_le_add_left (by omega) _)
          (Nat.add_le_add (by gcongr) (by exact Nat.one_le_iff_ne_zero.mpr (by positivity)))
      _ = _ := by ring
  have hr : (Fintype.card (Advice k m L) : ℝ) ≤ (m:ℝ)^6 * ((L:ℝ)+1)^2 := by
    exact_mod_cast hc
  apply (log_le_log (by positivity) hr).trans
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
  norm_num

private lemma budget_ok (ha : 0 < α) (hs : α ≤ 1/8) (hq : 0 < q)
    (hu : q < 1/4) (he : binEntropy q < (α/12)*log 2/8)
    (hm : 4000000 ≤ m) (hk : k ≤ m) (hM : M k ≤ 4*k*m)
    (had : 12 * log m ≤ bits α * m * log 2)
    (hL : 0 < L) (hS : (S:ℝ) ≤ 2^(bits α*m*logb 2 ((L:ℝ)+1))) :
    Budget k m L S α q := by
  have h2 := logTwo
  have hbase : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hb : 4 ≤ bits α * m := by
    apply le_of_mul_le_mul_right _ h2
    linarith [log_le_log (by norm_num) hbase]
  refine ⟨ha,hs,hq,hu,he,by unfold bits at hb; linarith,?_⟩
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  by_cases h : S = 0
  · rw [h,Nat.cast_zero,zero_mul]
    positivity
  have hp : (0:ℝ) < S := by exact_mod_cast Nat.pos_of_ne_zero h
  have hmsg := log_le_log hp hS
  rw [log_rpow (by norm_num),logb, mul_assoc,div_mul_cancel₀ _ h2.ne'] at hmsg
  have hbase' : 2 ≤ (L:ℝ)+1 := by
    have : (1:ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hlog := log_le_log (by norm_num) hbase'
  have h1 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ bits α*m by linarith)
  have h2' := mul_le_mul_of_nonneg_right hb (h2.trans_le hlog).le
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul hp.ne' (by positivity),log_rpow (by positivity)]
  have hc := log_advice hm hk hM L
  unfold bits at had hmsg h1 h2'
  linarith only [hc,had,hmsg,h1,h2']

private def factor (α q : ℝ) := α^2*q/(4608*10^15)

private lemma gap_base (ha : 0 < α) (hs : α ≤ 1/8) (hq : 0 < q)
    (ht : 0 < t) (hm : 0 < m) (hL : 0 < L) (hk : k = 2*t) :
    factor α q * (1-α)^t / ((k:ℝ)^6 * (M k:ℝ)^4 * (m:ℝ)^2 * (L:ℝ)^2) ≤
      gap k m L t α q := by
  have hp : 0 < 1 - α := by linarith
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkp : 0 < k := by omega
  have hMP : 0 < M k := by unfold M; positivity
  have hRP : 0 < R k m L := by unfold R; positivity
  have hr : (1:ℝ) ≤ R k m L := by exact_mod_cast hRP
  have hc : (k.choose t : ℝ) ≤ M k := by exact_mod_cast Nat.choose_le_two_pow k t
  have hc' : 0 < k.choose t := Nat.choose_pos (by omega)
  have hmesh := mesh_pos (by omega : 2 ≤ k) hm hL
  rw [gap,← hk,cutLoss]
  calc
    _ = α/12 * ((1-α)^t / (2*k*(M k:ℝ))) *
        (q * (α*m/24) / 2 * (mesh k m L / (m * (2*R k m L) : ℝ))) / 2 := by
      unfold mesh rate R factor
      push_cast
      field_simp
      ring
    _ ≤ _ := by
      gcongr <;> linarith

private lemma absorb {β σ δ : ℝ} (he : β = 6 + σ + 10*δ) (hs : 0 < σ)
    (ha : α ≤ 1/8) (hl : -(σ*log 2)/2 ≤ log (1-α))
    (hp : 0 < k) (hm : 0 < m) (hM : M k ≤ 4*k*m)
    (ht : (t:ℝ)*log 2 ≤ 2*log m) (hk : 4*(k:ℝ) ≤ (m:ℝ)^δ) :
    (m:ℝ)^(-β) * ((k:ℝ)^6 * (M k:ℝ)^4 * (m:ℝ)^2) ≤ (1-α)^t := by
  have h0 : 0 < 1-α := by linarith
  have hmp : 0 < M k := by unfold M; positivity
  have h1 := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) t)
  have h2 := mul_le_mul_of_nonneg_left ht hs.le
  have h3 := log_le_log (by positivity : (0:ℝ) < k)
    (le_trans (by linarith : (k:ℝ) ≤ 4*k) hk)
  have h4 : (M k:ℝ) ≤ (m:ℝ)^δ*m :=
    le_trans (by exact_mod_cast hM : (M k:ℝ) ≤ 4*k*m)
      (mul_le_mul_of_nonneg_right hk (by positivity))
  have h5 := log_le_log (by positivity) h4
  rw [log_rpow (by positivity)] at h3
  rw [log_mul (by positivity) (by positivity),log_rpow (by positivity)] at h5
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow,he]
  norm_num
  linarith only [h1,h2,h3,h5]

private lemma scales {δ b : ℝ} (hd : 0 < δ) (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop, 4000000 ≤ m ∧ 12*log m ≤ b*m*log 2 ∧
      ∃ t : ℕ, 0 < t ∧ m ≤ (2*t).choose t ∧ M (2*t) ≤ 4*(2*t)*m ∧
      (t:ℝ)*log 2 ≤ 2*log m ∧ 2*t ≤ m ∧ 4*((2*t:ℕ):ℝ) ≤ (m:ℝ)^δ := by
  have h2 := logTwo
  have hD : 0 < 16 / log 2 := by positivity
  filter_upwards [eventually_ge_atTop 4000000,
    log_small (show 0 < 12/(b*log 2) by positivity) zero_lt_one,
    log_small hD zero_lt_one,log_small hD hd] with m hm ha hk hd'
  rw [rpow_one,div_mul_eq_mul_div,(div_le_iff₀ (by positivity))] at ha
  rw [rpow_one] at hk
  obtain ⟨t,ht,hc,hM,hlog⟩ := choose_row (show 512 ≤ m by omega)
  have hu : 4*((2*t:ℕ):ℝ) ≤ 16 / log 2 * log m := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h2]
    push_cast
    linarith
  refine ⟨hm,by linarith, t,ht,hc,hM,hlog,?_,hu.trans hd'⟩
  have h : 4*(2*t) ≤ m := by exact_mod_cast hu.trans hk
  omega

private lemma drop_loss {x y z : ℝ} (hy : 0 < y) (hz : 0 < z)
    (hc : 0 < x) {u v : ℝ} (h : u*y ≤ v) :
    x*u/z ≤ x*v/(y*z) := by
  rw [div_le_div_iff₀ hz (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hc.le) hz.le]

end Design

open Design Filter

/-- A fixed rational instance defeats every deterministic controller within
the state budget. The same bound for randomized controllers follows by
averaging over the seed.
The paired zero labels and all padding share one law, in addition to the probe,
the k anchor laws and at most m data laws. No label has free history. -/
theorem rank_only_lower (β : ℝ) (hβ : 6 < β) :
    ∃ b c D : ℝ, 0 < b ∧ 0 < c ∧ 0 < D ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    ∃ k : ℕ, (k:ℝ) ≤ D * log m ∧ ∀ L : ℕ, 0 < L → ∀ z : ℕ,
    let n := 2*m*L+k+1+z
    ∃ I : Instance n, (Set.range I).ncard ≤ m+k+2 ∧
    (∀ i, ∀ v ∈ (I i).support, v ≤ 1 ∧ (∃ q : ℚ, v = q) ∧ ∃ q : ℚ, (I i).mass v = q) ∧
    0 < General.online (General.embed I) ∧
    ∀ S : ℕ, (S : ℝ) ≤ 2 ^ (b * m * logb 2 ((L:ℝ)+1)) → ∀ C : Controller n 0 S,
      c * (m:ℝ)^(-β) / (L:ℝ)^2 ≤
        General.online (General.embed I) - C.reward (General.embed I) none := by
  let σ := (β-6)/2
  let δ := (β-6)/20
  have hs : 0 < σ := by unfold σ; linarith
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨α,ha,hu,hl⟩ := choose_alpha hs
  obtain ⟨q,hq,hq',he⟩ := tolerance (show 0 < α/12 by positivity)
  have hb : 0 < bits α := by unfold bits; positivity
  have hc : 0 < factor α q := by unfold factor; positivity
  have h2 := logTwo
  obtain ⟨m₀,hscale⟩ := eventually_atTop.1 (scales hd hb)
  refine ⟨bits α,factor α q,4/log 2,hb,hc,by positivity,m₀,?_⟩
  intro m hge
  obtain ⟨hm,had,t,ht,hw,hM,hlog,hk,hpow⟩ := hscale m hge
  refine ⟨2*t,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ h2]
    push_cast
    linarith
  intro L hL z
  have hp : 0 < m := by omega
  obtain ⟨B⟩ := design_exists rfl ht hp hL hw z
  have lower (S : ℕ) (hS : (S:ℝ) ≤ 2^(bits α*m*logb 2 ((L:ℝ)+1)))
      (C : Controller (2*m*L+2*t+1+z) 0 S) :
      factor α q * (m:ℝ)^(-β) / (L:ℝ)^2 ≤
        General.online (General.embed B.game) - C.reward (General.embed B.game) none := by
    refine le_trans ?_ (B.finite_regret (budget_ok ha hu hq hq' he hm hk hM had hL hS) C)
    refine le_trans ?_ (gap_base ha hu hq ht hp hL rfl)
    have hmp : 0 < M (2*t) := by unfold M; positivity
    exact drop_loss (by positivity) (by positivity) hc
      (absorb (by unfold σ δ; ring) hs hu hl (by omega) hp hM hlog hpow)
  refine ⟨B.game,B.law_count,B.rational_game,?_,lower⟩
  let C : Controller (2*m*L+2*t+1+z) 0 1 :=
    ⟨∅,by simp,0,fun _ _ _ _ _ _ ↦ none,by intros; simp⟩
  have hS : ((1:ℕ):ℝ) ≤ 2^(bits α*m*logb 2 ((L:ℝ)+1)) := by
    rw [Nat.cast_one,logb]
    exact one_le_rpow (by norm_num) (by have := log_nonneg (by simp : 1 ≤ (L:ℝ)+1); positivity)
  have hpos : 0 < factor α q * (m:ℝ)^(-β) / (L:ℝ)^2 := by positivity
  exact lt_of_lt_of_le (hpos.trans_le (lower 1 hS C))
    (sub_le_self _ (Controller.reward_nonneg _ _ _))

/-- Multiplicative form. Since every value is at most one, the same is true
of the unrestricted online benchmark, so the absolute loss suffices. -/
theorem rank_only_relative (β : ℝ) (hβ : 6 < β) :
    ∃ b c D : ℝ, 0 < b ∧ 0 < c ∧ 0 < D ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    ∃ k : ℕ, (k:ℝ) ≤ D * log m ∧ ∀ L : ℕ, 0 < L → ∀ z : ℕ,
    let n := 2*m*L+k+1+z
    ∃ I : Instance n, (Set.range I).ncard ≤ m+k+2 ∧
    (∀ i, ∀ v ∈ (I i).support, v ≤ 1 ∧ (∃ q : ℚ, v = q) ∧ ∃ q : ℚ, (I i).mass v = q) ∧
    0 < General.online (General.embed I) ∧
    ∀ S : ℕ, (S : ℝ) ≤ 2 ^ (b * m * logb 2 ((L:ℝ)+1)) → ∀ C : Controller n 0 S,
      C.reward (General.embed I) none ≤
        (1 - c * (m:ℝ)^(-β) / (L:ℝ)^2) * General.online (General.embed I) := by
  obtain ⟨b,c,D,hb,hc,hD,m₀,h⟩ := rank_only_lower β hβ
  refine ⟨b,c,D,hb,hc,hD,m₀,?_⟩
  intro m hm
  obtain ⟨k,hk,h'⟩ := h m hm
  refine ⟨k,hk,?_⟩
  intro L hL z
  obtain ⟨I,hi,hv,hp,hreg⟩ := h' L hL z
  refine ⟨I,hi,hv,hp,?_⟩
  intro S hS C
  exact relative_of_absolute I C (fun i v hx ↦ (hv i v hx).1)
    (by positivity) (hreg S hS C)

end ProphetSeparation.PolyMemory

module

public import ProphetSeparation.Shape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interpolation of the pair inequality

Round one endpoint at a time. On a cell of width `D`, the cost is bounded by
`K * D^2` times the variance of a Bernoulli variable. A uniform penalty on
strict vertex pairs pays for both roundings even when two cells meet.
-/

@[expose] public noncomputable section

namespace ProphetSeparation
namespace Interpolation

open Set

/-- Linear interpolation with weight `p` on the second endpoint. -/
def mix (p x y : ℝ) : ℝ := (1 - p) * x + p * y

/-- One-coordinate interpolation estimate for a shape. -/
def Loss (φ : ℝ → ℝ → ℝ) (H K : ℝ) : Prop :=
  ∀ b y D a p : ℝ, 0 ≤ y → y ≤ b → 0 ≤ a → a ≤ D → y + a ≤ H → p ∈ Icc 0 1 →
    φ (b + p * D) (y + p * a) ≤ mix p (φ b y) (φ (b + D) (y + a)) +
      p * (1 - p) * (K * D ^ 2)

variable {p x y u v h H K c D : ℝ}

theorem mix_mono (hp : p ∈ Icc (0 : ℝ) 1) (hx : x ≤ u) (hy : y ≤ v) :
    mix p x y ≤ mix p u v := by
  exact add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left hy hp.1)

theorem mix_mem (hp : p ∈ Icc (0 : ℝ) 1) (hxy : x ≤ y) : mix p x y ∈ Icc x y := by
  have hl := mix_mono hp (le_refl x) hxy
  have hu := mix_mono hp hxy (le_refl y)
  have he (a : ℝ) : mix p a a = a := by unfold mix; ring
  rw [he] at hl hu
  exact ⟨hl, hu⟩

theorem mix_eq (p x y : ℝ) : mix p x y = x + p * (y - x) := by
  unfold mix
  ring

/-- Exact loss for the cubic is the sum of a variance and a covariance term.
The signs used here hold for any nondecreasing one-Lipschitz potential. -/
theorem cubic_loss (hc : 0 < c) (hc1 : c < 1) (hH : H ∈ Icc (0 : ℝ) 1) :
    Loss (Clock.cubic c H) H (Clock.alpha c H) := by
  obtain ⟨hK, _, _, h2⟩ := Clock.alpha_spec hc hc1 hH
  intro b y D a p hy hb ha hD _ hp
  let k := Clock.alpha c H
  let u := b - y + p * (D - a)
  have hu : 0 ≤ u := add_nonneg (sub_nonneg.mpr hb) (mul_nonneg hp.1 (sub_nonneg.mpr hD))
  have hz : 0 ≤ (D - a) * a := mul_nonneg (sub_nonneg.mpr hD) ha
  have hcov : c * ((D - a) * a) * (1 - k * (2 * y + a)) ≤ 2 * k * ((D - a) * a) := by
    refine le_trans (mul_le_of_le_one_right (mul_nonneg hc.le hz)
      (sub_le_self _ (mul_nonneg hK.le (by linarith)))) ?_
    exact mul_le_mul_of_nonneg_right h2 hz
  have hv : k * (1 - c * u) * a ^ 2 ≤ k * a ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK.le
      (sub_le_self _ (mul_nonneg hc.le hu))) (sq_nonneg _)
  have hsum : k * (1 - c * u) * a ^ 2 + c * ((D - a) * a) * (1 - k * (2 * y + a)) ≤
      k * D ^ 2 := by
    have hs : 0 ≤ k * (D - a) ^ 2 := mul_nonneg hK.le (sq_nonneg _)
    linarith only [hcov, hv, hs]
  have ht := mul_le_mul_of_nonneg_left hsum (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))
  dsimp only [k, u] at ht
  unfold mix Clock.cubic
  linarith only [ht]

/-- Jensen bound on the right side of the pair inequality for the upper endpoint. -/
theorem mix_quotient (hp : p ∈ Icc (0 : ℝ) 1) (hh : 0 ≤ h) (hu : 0 ≤ u)
    (hx : 0 < x) (hy : 0 < y) :
    mix p (h * (1 - u / x)) (h * (1 - u / y)) ≤ h * (1 - u / mix p x y) := by
  have hm : 0 < mix p x y := by
    have h1 := mix_mono hp (min_le_left x y) (min_le_right x y)
    have hi : mix p (min x y) (min x y) = min x y := by unfold mix; ring
    rw [hi] at h1
    exact (lt_min hx hy).trans_le h1
  have h0 := mul_nonneg (mul_nonneg hh hu)
    (mul_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2)) (sq_nonneg (x - y)))
  rw [mix]
  field_simp
  unfold mix
  linarith only [h0]


variable {φ : ℝ → ℝ → ℝ}

/-- Interpolation between the two left endpoints (in reverse order of length). -/
theorem Loss.left (hs : Loss φ H K) {l m a b d q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : b ≤ H) (hd : d ∈ Icc 0 D)
    (hg : b - (a + d) ∈ Icc 0 (m - (l + D))) :
    φ (m - mix q l (l + D)) (b - mix q a (a + d)) ≤
      mix q (φ (m - l) (b - a)) (φ (m - (l + D)) (b - (a + d))) +
        q * (1 - q) * (K * D ^ 2) := by
  have hq' : 1 - q ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hq.2, sub_le_self _ hq.1⟩
  have ht := hs _ _ _ _ _ hg.1 hg.2 hd.1 hd.2 (by linarith) hq'
  have he (x y z : ℝ) : x - (y + z) + (1 - q) * z = x - mix q y (y + z) := by
    unfold mix
    ring
  have he' (x y z : ℝ) : x - (y + z) + z = x - y := by ring
  rw [he, he, he', he'] at ht
  refine ht.trans_eq ?_
  unfold mix
  ring

/-- The slack in three strict pairs pays for both coordinate variances.
The fourth pair can be the common endpoint of adjacent cells. -/
private theorem corner_bound {q L A B C E r s t u : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) (hL : 0 ≤ L)
    (hA : A + L ≤ r) (hB : B ≤ s) (hC : C + L ≤ t) (hE : E + L ≤ u) :
    mix p (mix q A B + q * (1 - q) * L) (mix q C E + q * (1 - q) * L) +
      p * (1 - p) * L ≤ mix p (mix q r s) (mix q t u) := by
  refine le_trans ?_ (mix_mono hp (mix_mono hq hA hB) (mix_mono hq hC hE))
  have he := mul_nonneg (add_nonneg (sq_nonneg (p - (1 - q) / 2))
    (mul_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num) (sq_nonneg (1 - q)))) hL
  unfold mix
  linarith only [he]

/-- Interpolate a pair of distinct cells, including adjacent cells. -/
theorem two_cells (hs : Loss φ H K) (hh : 0 ≤ h) (hK : 0 ≤ K)
    {l m a b d e q : ℝ} (hl : 0 ≤ l) (hm : 0 < m)
    (ha : 0 ≤ a) (hb : b + e ≤ H)
    (hd : d ∈ Icc 0 D) (he : e ∈ Icc 0 D)
    (hg : b - (a + d) ∈ Icc 0 (m - (l + D)))
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (h00 : φ (m - l) (b - a) + K * D ^ 2 ≤ h * (1 - l / m))
    (h01 : φ (m - (l + D)) (b - (a + d)) ≤ h * (1 - (l + D) / m))
    (h10 : φ (m + D - l) (b + e - a) + K * D ^ 2 ≤ h * (1 - l / (m + D)))
    (h11 : φ (m + D - (l + D)) (b + e - (a + d)) + K * D ^ 2 ≤
      h * (1 - (l + D) / (m + D))) :
    φ (mix p m (m + D) - mix q l (l + D)) (mix p b (b + e) - mix q a (a + d)) ≤
      h * (1 - mix q l (l + D) / mix p m (m + D)) := by
  have hD := hd.1.trans hd.2
  have h0 := hs.left hq ha ((le_add_of_nonneg_right he.1).trans hb) hd hg
  have hg' : b + e - (a + d) ∈ Icc 0 (m + D - (l + D)) :=
    ⟨by linarith [hg.1, he.1], by linarith [hg.2, he.2]⟩
  have h1 := hs.left hq ha hb hd hg'
  have hma := mix_mem hq (show a ≤ a + d from le_add_of_nonneg_right hd.1)
  have hml := mix_mem hq (show l ≤ l + D from le_add_of_nonneg_right hD)
  have h2 : 0 ≤ b - mix q a (a + d) := by linarith [hg.1, hma.2]
  have h3 : b - mix q a (a + d) ≤ m - mix q l (l + D) := by
    unfold mix
    linarith only [hg.2, mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr hd.2)]
  have ht := hs _ _ _ _ _ h2 h3 he.1 he.2 (by linarith [hma.1]) hp
  have hr (x y z : ℝ) : x - y + p * z = mix p x (x + z) - y := by
    unfold mix
    ring
  have hr' (x y z : ℝ) : x - y + z = x + z - y := by ring
  rw [hr, hr, hr', hr'] at ht
  refine ht.trans ((add_le_add (mix_mono hp h0 h1) le_rfl).trans ?_)
  have hL := mul_nonneg hK (sq_nonneg D)
  refine (corner_bound hp hq hL h00 h01 h10 h11).trans ?_
  refine le_trans ?_ (mix_quotient hp hh (hl.trans hml.1) hm
    (show 0 < m + D from add_pos_of_pos_of_nonneg hm hD))
  exact le_of_eq (by unfold mix; simp only [div_eq_mul_inv]; ring)


/-- Coordinate of a uniform grid point. -/
def node (D : ℝ) (i : ℕ) : ℝ := i * D

/-- Finite checks needed from the grid of heights `g`. -/
structure Grid (φ : ℝ → ℝ → ℝ) (h H K D : ℝ) (M : ℕ) (g : ℕ → ℝ) : Prop where
  pos : 0 < D
  endpt : node D M = 1
  zero : g 0 = 0
  last : g M ≤ H
  step : ∀ i < M, g (i + 1) - g i ∈ Icc 0 D
  slope : ∀ i < M, node D (i + 1) * (g (i + 1) - g i) ≤ h * D
  pair : ∀ i j, i < j → j ≤ M →
    φ (node D j - node D i) (g j - g i) + K * D ^ 2 ≤ h * (1 - node D i / node D j)

variable {M : ℕ} {g : ℕ → ℝ}

theorem node_succ (D : ℝ) (i : ℕ) : node D (i + 1) = node D i + D := by
  simp [node, add_mul]

private theorem exists_cell (hD : 0 < D) (hM : 0 < M) (hx : x ∈ Icc 0 (node D M)) :
    ∃ i < M, ∃ p ∈ Icc (0 : ℝ) 1, x = mix p (node D i) (node D (i + 1)) := by
  rcases hx.2.eq_or_lt with he | he
  · exact ⟨M - 1, Nat.sub_lt hM Nat.one_pos, 1, ⟨zero_le_one, le_rfl⟩,
      by simp [mix, Nat.sub_add_cancel hM, he]⟩
  have ht := div_nonneg hx.1 hD.le
  let i := ⌊x / D⌋₊
  have hu : i < M := (Nat.floor_lt ht).mpr ((div_lt_iff₀ hD).mpr he)
  have hl : node D i ≤ x := (le_div_iff₀ hD).mp (Nat.floor_le ht)
  have hr : x < node D (i + 1) := by
    unfold node
    rw [Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hD).mp (Nat.lt_floor_add_one _)
  rw [node_succ] at hr
  refine ⟨i, hu, (x - node D i) / D,
    ⟨div_nonneg (sub_nonneg.mpr hl) hD.le, (div_le_one hD).mpr (by linarith)⟩, ?_⟩
  rw [node_succ, mix_eq, add_sub_cancel_left, div_mul_cancel₀ _ hD.ne', add_sub_cancel]

variable (G : Grid φ h H K D M g)
include G

theorem Grid.inc {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M) :
    g j - g i ∈ Icc 0 (node D j - node D i) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    obtain ⟨ha, hb⟩ := ih (by omega)
    obtain ⟨hc, hd⟩ := G.step j hj
    rw [node_succ]
    constructor <;> linarith

theorem Grid.order {i j : ℕ} {q : ℝ} (hi : i < M)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hlt : mix p (node D i) (node D (i + 1)) < mix q (node D j) (node D (j + 1))) :
    i < j ∨ i = j ∧ p < q := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact Or.inl h
  · simp only [node_succ, mix_eq, add_sub_cancel_left] at hlt
    exact Or.inr ⟨rfl, lt_of_mul_lt_mul_right (lt_of_add_lt_add_left hlt) G.pos.le⟩
  · have hu (k : ℕ) : node D k ≤ node D (k + 1) := by
      rw [node_succ]; exact le_add_of_nonneg_right G.pos.le
    have h1 := (mix_mem hp (hu i)).1
    have h2 := (mix_mem hq (hu j)).2
    obtain ⟨h3, h4⟩ := G.inc h hi.le
    exfalso
    linarith only [h1, h2, h3, h4, hlt]

theorem Grid.interp_inc {i j : ℕ} {q : ℝ} (hi : i < M) (hj : j < M)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hlt : mix p (node D i) (node D (i + 1)) < mix q (node D j) (node D (j + 1))) :
    mix q (g j) (g (j + 1)) - mix p (g i) (g (i + 1)) ∈
      Icc 0 (mix q (node D j) (node D (j + 1)) - mix p (node D i) (node D (i + 1))) := by
  obtain ⟨ha, hb⟩ := G.step i hi
  rcases G.order hi hp hq hlt with hij | ⟨rfl, hpq⟩
  · obtain ⟨hc, hd⟩ := G.step j hj
    obtain ⟨he, hf⟩ := G.inc hij hj.le
    rw [node_succ] at hf
    rw [node_succ, node_succ]
    unfold mix
    constructor
    · linarith only [he, mul_nonneg (sub_nonneg.mpr hp.2) ha, mul_nonneg hq.1 hc]
    · linarith only [hf, mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hp.2),
        mul_le_mul_of_nonneg_left hd hq.1]
  · rw [node_succ]
    unfold mix
    constructor
    · linarith only [mul_nonneg (sub_nonneg.mpr hpq.le) ha]
    · linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hpq.le)]


theorem Grid.height {i : ℕ} (hi : i ≤ M) : g i ∈ Icc (0 : ℝ) H := by
  have hl := (G.inc (Nat.zero_le i) hi).1
  rw [G.zero, sub_zero] at hl
  exact ⟨hl, (sub_nonneg.mp (G.inc hi le_rfl).1).trans G.last⟩

theorem Grid.distinct (hs : Loss φ H K) (hh : 0 ≤ h) (hK : 0 ≤ K) (hz : φ 0 0 = 0)
    {i j : ℕ} {q : ℝ} (hij : i < j) (hj : j < M)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    φ (mix q (node D j) (node D (j + 1)) - mix p (node D i) (node D (i + 1)))
      (mix q (g j) (g (j + 1)) - mix p (g i) (g (i + 1))) ≤
    h * (1 - mix p (node D i) (node D (i + 1)) / mix q (node D j) (node D (j + 1))) := by
  have hi : i < M := hij.trans hj
  have hl : 0 ≤ node D i := mul_nonneg (Nat.cast_nonneg _) G.pos.le
  have hm : 0 < node D j := mul_pos (Nat.cast_pos.mpr (Nat.zero_le i |>.trans_lt hij)) G.pos
  have hb : g j + (g (j + 1) - g j) ≤ H := by
    rw [add_sub_cancel]
    exact (G.height hj).2
  have hg := G.inc hij hj.le
  rw [node_succ] at hg
  have h0 := G.pair i j hij hj.le
  have h1 := G.pair i (j + 1) (by omega) hj
  have h2 := G.pair (i + 1) (j + 1) (by omega) hj
  have h3 : φ (node D j - node D (i + 1)) (g j - g (i + 1)) ≤
      h * (1 - node D (i + 1) / node D j) := by
    rcases Nat.eq_or_lt_of_le hij with he | he
    · change i + 1 = j at he
      rw [he, sub_self, sub_self, hz, div_self hm.ne', sub_self, mul_zero]
    · exact (le_add_of_nonneg_right (mul_nonneg hK (sq_nonneg D))).trans (G.pair _ _ he hj.le)
  rw [node_succ] at h1 h3
  rw [node_succ, node_succ] at h2 ⊢
  have hr := two_cells (p := q) (q := p) hs hh hK hl hm (G.height hi.le).1 hb
    (G.step i hi) (G.step j hj)
  simp only [add_sub_cancel] at hr
  exact hr hg hq hp h0 h3 h1 h2

theorem Grid.same {i : ℕ} {q : ℝ} (hi : i < M)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) (hpq : p < q)
    (hs : ∀ b y, 0 ≤ y → y ≤ b → b ≤ 1 → y ≤ H → φ b y ≤ y) :
    mix q (node D i) (node D (i + 1)) *
      φ (mix q (node D i) (node D (i + 1)) - mix p (node D i) (node D (i + 1)))
        (mix q (g i) (g (i + 1)) - mix p (g i) (g (i + 1))) ≤
    h * (mix q (node D i) (node D (i + 1)) - mix p (node D i) (node D (i + 1))) := by
  have hn : node D i ≤ node D (i + 1) := by
    rw [node_succ]; exact le_add_of_nonneg_right G.pos.le
  have hm := mix_mem hq hn
  have ht := (show 0 ≤ node D i from mul_nonneg (Nat.cast_nonneg _) G.pos.le).trans hm.1
  have hlt : mix p (node D i) (node D (i + 1)) < mix q (node D i) (node D (i + 1)) := by
    simp only [node_succ, mix_eq, add_sub_cancel_left]
    exact add_lt_add_right (mul_lt_mul_of_pos_right hpq G.pos) _
  obtain ⟨hy, hu⟩ := G.interp_inc hi hi hp hq hlt
  have hg := sub_nonneg.mp (G.step i hi).1
  have hyH := ((sub_le_self (mix q (g i) (g (i + 1)))
    ((G.height hi.le).1.trans (mix_mem hp hg).1)).trans
    ((mix_mem hq hg).2.trans (G.height hi).2))
  have hN := G.inc (i := i + 1) hi (le_refl M)
  have hub := (sub_nonneg.mp (hN.1.trans hN.2)).trans_eq G.endpt
  have hl := (show 0 ≤ node D i from mul_nonneg (Nat.cast_nonneg _) G.pos.le)
  have hb := (sub_le_self (mix q (node D i) (node D (i + 1)))
    (hl.trans (mix_mem hp hn).1)).trans (hm.2.trans hub)
  refine (mul_le_mul_of_nonneg_left (hs _ _ hy hu hb hyH) ht).trans
    ((mul_le_mul_of_nonneg_right hm.2 hy).trans ?_)
  have he := mul_le_mul_of_nonneg_left (G.slope i hi) (sub_nonneg.mpr hpq.le)
  rw [node_succ] at he ⊢
  unfold mix
  linarith only [he]

private theorem Grid.extend (x : ℝ) : ∃ y : ℝ, x ∈ Icc (0 : ℝ) 1 →
    (x = 0 → y = 0) ∧ (x = 1 → y = g M) ∧
    ∃ i < M, ∃ p ∈ Icc (0 : ℝ) 1,
      x = mix p (node D i) (node D (i + 1)) ∧ y = mix p (g i) (g (i + 1)) := by
  have hM : 0 < M := by
    by_contra! h
    have he := G.endpt
    simp [node, Nat.eq_zero_of_le_zero h] at he
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · by_cases h0 : x = 0
    · subst x
      exact ⟨0, fun _ ↦ ⟨by simp, by simp, 0, hM, 0, ⟨le_rfl, zero_le_one⟩,
        by simp [mix, node], by simp [mix, G.zero]⟩⟩
    by_cases h1 : x = 1
    · subst x
      exact ⟨g M, fun _ ↦ ⟨by simp, by simp, M - 1, Nat.sub_lt hM Nat.one_pos,
        1, ⟨zero_le_one, le_rfl⟩, by simp [mix, Nat.sub_add_cancel hM, G.endpt],
        by simp [mix, Nat.sub_add_cancel hM]⟩⟩
    obtain ⟨i, hi, p, hp, he⟩ := exists_cell G.pos hM (x := x) (by rwa [G.endpt])
    exact ⟨_, fun _ ↦ ⟨fun h ↦ (h0 h).elim, fun h ↦ (h1 h).elim, i, hi, p, hp, he, rfl⟩⟩
  · exact ⟨0, fun h ↦ (hx h).elim⟩

/-- All the real-variable constraints follow from the finite grid checks. -/
theorem Grid.potential (hs : Loss φ H K) (hh : 0 ≤ h) (hK : 0 ≤ K) (hz : φ 0 0 = 0)
    (hφ : ∀ b y, 0 ≤ y → y ≤ b → b ≤ 1 → y ≤ H → φ b y ≤ y) :
    ∃ f, Chain.Potential h H φ f ∧ f 1 = g M := by
  let f (x : ℝ) := (G.extend x).choose
  have hf (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) := (G.extend x).choose_spec hx
  have h1 : f 1 = g M := (hf _ ⟨zero_le_one, le_rfl⟩).2.1 rfl
  have h0 : f 0 = 0 := (hf _ ⟨le_rfl, zero_le_one⟩).1 rfl
  refine ⟨f, ⟨h0, h1.le.trans G.last, ?_, ?_⟩, h1⟩
  · intro l m hl hlm hm
    rcases hlm.eq_or_lt with rfl | he
    · simp
    obtain ⟨i, hi, p, hp, hx, ha⟩ := (hf l ⟨hl, hlm.trans hm⟩).2.2
    obtain ⟨j, hj, q, hq, hy, hb⟩ := (hf m ⟨hl.trans hlm, hm⟩).2.2
    unfold f
    rw [ha, hb, hx, hy]
    rw [hx, hy] at he
    exact G.interp_inc hi hj hp hq he
  · intro l m hl hlm hm
    rcases hlm.eq_or_lt with rfl | he
    · simp [hz]
    obtain ⟨i, hi, p, hp, hx, ha⟩ := (hf l ⟨hl, hlm.trans hm⟩).2.2
    obtain ⟨j, hj, q, hq, hy, hb⟩ := (hf m ⟨hl.trans hlm, hm⟩).2.2
    have hlt := he
    rw [hx, hy] at hlt
    rcases G.order hi hp hq hlt with hij | ⟨rfl, hpq⟩
    · have ha' := G.distinct hs hh hK hz hij hj hp hq
      unfold f
      rw [← hx, ← hy, ← ha, ← hb] at ha'
      have hm' := hl.trans_lt he
      refine (mul_le_mul_of_nonneg_left ha' hm'.le).trans_eq ?_
      field_simp
    · unfold f
      rw [ha, hb, hx, hy]
      exact G.same hi hp hq hpq hφ


omit G in
/-- Specialization of the interpolation theorem to the clock cubic. -/
theorem Grid.cubic_potential
    (hc : 0 < c) (hc1 : c < 1) (hh : 0 ≤ h) (hH : H ∈ Icc (0 : ℝ) 1)
    (hg : Grid (Clock.cubic c H) h H (Clock.alpha c H) D M g) :
    ∃ f, Chain.Potential h H (Clock.cubic c H) f ∧ f 1 = g M := by
  have hK := (Clock.alpha_spec hc hc1 hH).1
  refine hg.potential (cubic_loss hc hc1 hH) hh hK.le (by simp [Clock.cubic]) ?_
  intro b y hy hby hb _
  have hu : c * (b - y) ≤ 1 :=
    (mul_le_of_le_one_right hc.le ((sub_le_self _ hy).trans hb)).trans hc1.le
  unfold Clock.cubic
  exact (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hu) hy)
    (sub_le_self _ (mul_nonneg hK.le hy))).trans
    (mul_le_of_le_one_left hy (sub_le_self _ (mul_nonneg hc.le (sub_nonneg.mpr hby))))

end Interpolation

end ProphetSeparation

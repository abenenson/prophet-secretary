module

public import ProphetSeparation.SignCert.Enclose
import Mathlib.Tactic.Linarith

/-!
# Soundness of the depletion checker

Each successful leaf either contradicts a necessary price inequality or supplies
a strictly negative dual integral for every admissible weight. Closed bisections
preserve this alternative, including on the splitting face.
-/

@[expose] public section
noncomputable section
namespace ProphetSeparation.SignCert.Checker

open ProphetSeparation.SignCert (L D z v)
open Real intervalIntegral

variable {P X B : ℝ} {W : ℝ → ℝ} {pi ai bi : I} {r : Coord}
  {p a b price pa : A} {cuts : ℕ} {first : Bool}

/-- The two stationarity constraints imply a negative depletion integral. -/
def Conclusion (P X B : ℝ) (W : ℝ → ℝ) : Prop :=
  (∫ x in (0 : ℝ)..1, W x * c₁ P X B x) = 0 →
  (∫ x in (0 : ℝ)..1, W x * c₂ P X B x) = 0 →
  (∫ x in (0 : ℝ)..1, W x * jRow P X B x) < 0

theorem gap_eq (g : Domain P X B) :
    SignCert.E P X * SignCert.F P (B-min X B) + SignCert.E P (max X B) * z P X B =
      v P X B - SignCert.F P X := by
  have e := F_add P X g.mass.1 (B-min X B)
  rw [show X+(B-min X B) = max X B by linarith [minmax_eq X B]] at e
  unfold v
  linarith

theorem ordered_terms (ha : a.Has r X) (hb : b.Has r B)
    (h₁ : first = true → X ≤ B) (h₂ : first = false → B ≤ X) :
    (if first then b else a).Has r (max X B) ∧
    (if first then a else b).Has r (min X B) ∧
    (if first then b-a else zero).Has r (B-min X B) ∧
    (if first then zero else a-b).Has r (X-min X B) := by
  cases first
  · rw [min_eq_right (h₂ rfl), max_eq_left (h₂ rfl), sub_self]
    exact ⟨ha, hb, has_zero, ha.sub hb⟩
  · rw [min_eq_left (h₁ rfl), max_eq_right (h₁ rfl), sub_self]
    exact ⟨hb, ha, hb.sub ha, has_zero⟩

set_option maxHeartbeats 800000 in
theorem dual_bound (d : Hint) (g : Domain P X B) (w : Weight P X B W)
    (hpi : pi.Has P) (rp : pi.Range (4*S)) (hp : p.Has r P)
    (ha : a.Has r X) (hb : b.Has r B)
    (hprice : price.Has r (SignCert.F P X)) (hpa : pa.Has r (SignCert.E P X))
    (h₁ : first = true → X ≤ B) (h₂ : first = false → B ≤ X) (hn : 0 < cuts) :
    (∫ x in (0 : ℝ)..1, W x * d.coeffs.row P X B x) ≤
      val (dual d pi p a b price pa cuts first) := by
  obtain ⟨hu, hw, hl, hi⟩ := ordered_terms ha hb h₁ h₂
  have hU := mass_arg g ⟨g.stream.1.le.trans (le_max_right X B), g.horizon.1.trans g.horizon.2⟩
  have hm := le_min g.sure.1.le g.stream.1.le
  have hL := mass_arg g (x := B-min X B) ⟨sub_nonneg.mpr (min_le_right _ _),
    (sub_le_self _ hm).trans g.stream.2⟩
  have hz := Z_has g hp hw hb first h₂
  have hE := encE_has (hp.mul hu) hU
  have hg := (hpa.mul (moment_base hp hl hL (j := 0) (by decide))).add (hE.mul hz)
  change A.Has _ r (SignCert.E P X * SignCert.F P (B-min X B) +
    SignCert.E P (max X B) * z P X B) at hg
  rw [gap_eq g] at hg
  have hv := (moment_base hp hu hU (j := 0) (by decide)).add (hE.mul hz)
  have hlog := LR_has (hp.mul hz) ⟨mul_nonneg g.mass.1.le g.z_bounds.1.1, g.z_bounds.2⟩
  have he := (has_one.sub hu).minimum (hz.mul hlog)
  have hd := hu.add he
  have ee : min (1-max X B) (z P X B * L (P*z P X B)) = D P X B-max X B := by
    simp [D]
  rw [ee] at he
  have base := baseline_has d g hp hb hu hl hi hprice hpa hg hv hd
  have idle := idle_has d g w hpi rp hi first h₁
  have tail := tail_has g w hpi rp hd hi he
  have ht := decline_has d g hp hprice hv hd
    ⟨g.stream.1.le.trans g.B_le, g.horizon.2⟩
  have hid := (unit_has ⟨sub_nonneg.mpr (min_le_left X B),
    (sub_le_self _ hm).trans g.sure_le⟩).meet hi.box
  have hex := (unit_has ⟨sub_nonneg.mpr g.horizon.1,
    (sub_le_self _ (g.stream.1.le.trans (le_max_right X B))).trans g.horizon.2⟩).meet he.box
  have panels := panels_has d g w hpi rp hp hu hprice hv hid hex (meet_range' _).1 hn
  rw [d.coeffs.reduce w g]
  exact (((base.box.add idle).add (tail.mul ht)).add panels).2

set_option maxHeartbeats 900000 in
theorem ordered_sound (g : Domain P X B) (w : Weight P X B W)
    (hp : pi.Has P) (rp : pi.Range (4*S)) (ha : ai.Has X) (hb : bi.Has B)
    (h₁ : first = true → X ≤ B) (h₂ : first = false → B ≤ X) (hn : 0 < cuts)
    (d : Option Hint) (ok : ordered pi ai bi cuts first d = true) : Conclusion P X B W := by
  obtain ⟨r,hp',ha',hb'⟩ := coordinates hp ha hb
  have hx := mass_arg g ⟨g.sure.1.le, g.sure_le⟩
  have hprice := moment_base hp' ha' hx (j := 0) (by decide)
  have hpa := encE_has (hp'.mul ha') hx
  cases d with
  | none =>
    have hE := encE_has hp' ⟨g.mass.1.le, g.mass.2.trans (by norm_num)⟩
    have hF := moment_base hp' has_one
      (mass_arg g ⟨zero_le_one,le_rfl⟩) (j := 0) (by decide)
    have upper := ((num_has 1000).scale hprice).sub ((num_has 724).scale hpa)
    have lower := (((num_has 1000).scale hprice).mul hE).sub ((num_has 38).scale hF)
    simp only [Int.cast_ofNat] at upper lower
    exfalso
    rcases Bool.or_eq_true_iff.mp ok with h | h <;> replace h := of_decide_eq_true h
    · exact (sub_nonpos.mpr g.upper).not_gt ((val_pos.mpr h).trans_le upper.box.1)
    · have he : val _ < val 0 := val_lt.mpr h
      rw [val_zero] at he
      have hE1 : SignCert.E P 1 = exp (-P) := by simp [SignCert.E]
      have hl := g.lower
      rw [hE1] at hl
      exact (sub_nonneg.mpr hl).not_gt (lower.box.2.trans_lt he)
  | some h =>
    replace ok := of_decide_eq_true ok
    have he : val _ < val 0 := val_lt.mpr ok
    rw [val_zero] at he
    have hneg := (dual_bound h g w hp rp hp' ha' hb' hprice hpa h₁ h₂ hn).trans_lt he
    intro e₁ e₂
    exact h.coeffs.sign w g e₁ e₂ (by simp only [Hint.coeffs]; split <;> simp) hneg

theorem prune_false (g : Domain P X B)
    (hp : pi.Has P) (rp : pi.Range (4*S)) (ha : ai.Has X) (ra : ai.Range S)
    (ok : check .prune pi ai bi = true) : False := by
  have price := (num_has 1000).mul (encF_has hp ha rp ra)
  have h := hp.prod_range ha rp ra
  have ea := negExp_interval (hp.mul ha) h.1 h.2
  have ep := negExp_interval hp rp.1 rp.2
  have top := (num_has 724).mul (pt_has (negExp (pi*ai).l).h)
  have mid := price.mul (pt_has (negExp pi.l).h)
  have bot := (num_has 38).mul (encF_has hp one_has rp (by unfold I.Range; decide))
  simp only [Int.cast_ofNat] at price top mid bot
  simp only [check, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with h₁ | h₂
  · have h' := top.2.trans_lt ((val_lt.mpr h₁).trans_le price.1)
    exact h'.not_ge (g.upper.trans (mul_le_mul_of_nonneg_left ea.2 (by norm_num)))
  · have h' := mid.2.trans_lt ((val_lt.mpr h₂).trans_le bot.1)
    have hE1 : SignCert.E P 1 = exp (-P) := by simp [SignCert.E]
    have hl := g.lower
    rw [hE1] at hl
    have hF : 0 ≤ SignCert.F P X :=
      integral_nonneg g.sure.1.le fun y hy ↦
        mul_nonneg (pow_nonneg hy.1 _) (exp_pos _).le
    exact h'.not_ge (hl.trans (mul_le_mul_of_nonneg_left ep.2 (by positivity)))

theorem I.Has.split_range {i : I} {x : ℝ} {n : ℤ} (h : i.Has x) (hr : i.Range n) :
    i.low.Range n ∧ i.high.Range n :=
  ⟨⟨hr.1, (val_le.mp h.center.2).trans hr.2⟩, ⟨hr.1.trans (val_le.mp h.center.1), hr.2⟩⟩

theorem I.Has.project {i j : I} {x y : ℝ} (h : i.Has x) (h' : j.Has y) (he : x ≤ y) :
    ¬j.h < i.l ∧ (⟨i.l, min i.h j.h⟩ : I).Has x ∧ (⟨max j.l i.l, j.h⟩ : I).Has y := by
  refine ⟨(val_le.mp (h.1.trans (he.trans h'.2))).not_gt, ⟨h.1, ?_⟩, ⟨?_,h'.2⟩⟩
  · rw [val_min]
    exact le_min h.2 (he.trans h'.2)
  · rw [val_max]
    exact max_le h'.1 (h.1.trans he)

/-- An accepted tree certifies the sign at every admissible point of the box. -/
theorem check_sound (g : Domain P X B) (w : Weight P X B W)
    (hp : pi.Has P) (rp : pi.Range (4*S)) (ha : ai.Has X) (ra : ai.Range S)
    (hb : bi.Has B) (tree : Tree) (ok : check tree pi ai bi = true) :
    Conclusion P X B W := by
  induction tree generalizing pi ai bi with
  | prune => exact (prune_false g hp rp ha ra ok).elim
  | leaf n l r =>
    rw [check, Bool.and_eq_true, Bool.and_eq_true] at ok
    have hn := of_decide_eq_true ok.1.1
    rcases le_total X B with he | he
    · obtain ⟨h,h₁,h₂⟩ := ha.project hb he
      have ht := (Bool.or_eq_true_iff.mp ok.1.2).resolve_left fun e ↦ h (of_decide_eq_true e)
      exact ordered_sound g w hp rp h₁ h₂ (first := true) (fun _ ↦ he)
        (by simp) hn l ht
    · obtain ⟨h,h₁,h₂⟩ := hb.project ha he
      have ht := (Bool.or_eq_true_iff.mp ok.2).resolve_left fun e ↦ h (of_decide_eq_true e)
      rw [min_comm] at h₁
      exact ordered_sound g w hp rp h₂ h₁ (first := false) (by simp)
        (fun _ ↦ he) hn r ht
  | splitP l r ih₁ ih₂ =>
    rw [check, Bool.and_eq_true] at ok
    rcases le_total P (val pi.mid) with h | h
    · exact ih₁ (hp.down h) (hp.split_range rp).1 ha ra hb ok.1
    · exact ih₂ (hp.up h) (hp.split_range rp).2 ha ra hb ok.2
  | splitA l r ih₁ ih₂ =>
    rw [check, Bool.and_eq_true] at ok
    rcases le_total X (val ai.mid) with h | h
    · exact ih₁ hp rp (ha.down h) (ha.split_range ra).1 hb ok.1
    · exact ih₂ hp rp (ha.up h) (ha.split_range ra).2 hb ok.2
  | splitB l r ih₁ ih₂ =>
    rw [check, Bool.and_eq_true] at ok
    rcases le_total B (val bi.mid) with h | h
    · exact ih₁ hp rp ha ra (hb.down h) ok.1
    · exact ih₂ hp rp ha ra (hb.up h) ok.2

/-- The rounded root contains every point in the statement. -/
theorem sign_of_check (tree : Tree)
    (ok : check tree ⟨0,246290604621824⟩ ⟨0,50946970784629⟩ ⟨0,70368744177664⟩ = true) :
    Sign := by
  intro P X B W g w
  have hp : (⟨0,246290604621824⟩ : I).Has P :=
    ⟨by simpa using g.mass.1.le, g.mass.2.trans (by norm_num [val,S])⟩
  have ha : (⟨0,50946970784629⟩ : I).Has X :=
    ⟨by simpa using g.sure.1.le, g.sure.2.trans (by norm_num [val,S])⟩
  exact check_sound g w hp (by unfold I.Range; decide) ha (by unfold I.Range; decide)
    (unit_has ⟨g.stream.1.le,g.stream.2⟩) tree ok

end ProphetSeparation.SignCert.Checker

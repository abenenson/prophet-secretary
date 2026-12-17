module

public import ProphetSeparation.WindowStrong.Contradiction
public import ProphetSeparation.Window.Scale
public import ProphetSeparation.Dyadic

/-!
# Uniform separation by one part in a hundred billion

The adaptive rule may use the values and identities of rejected offers.
The comparison constant is the optimal worst-case guarantee of first-eligible
rules on finite supports. The transfer to general laws uses the same finite
bound without a further loss in the margin.
-/

public noncomputable section

namespace ProphetSeparation

variable {n : ℕ}

/-- On every finite-support instance with uniform order without replacement,
the optimal adaptive reward is at least the prophet value times the
first-eligible guarantee plus a uniform margin of `10⁻¹¹` in the ratio. -/
theorem c_first_add_mul_prophet_le_online (I : Instance n) :
    (c_first + 1 / 10^11) * prophet I ≤ online I := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp [prophet, joint, best, online, bellman]
  rcases (Date.prophet_nn I hn).eq_or_lt with hp | hp
  · rw [← hp, mul_zero]
    exact online_nonneg I
  by_contra! h
  have hr := inv_nonneg.mpr hp.le
  apply WindowStrong.no_tight_finite hn (Window.scale I (prophet I)⁻¹ hr).table
  constructor
  · rw [Window.prophet_scale, inv_mul_cancel₀ hp.ne']
  · rw [Window.online_scale, ← div_eq_inv_mul]
    exact (div_le_iff₀ hp).mpr h.le

/-- The finite-support adaptive constant exceeds the first-eligible
constant by at least `10⁻¹¹`. -/
theorem c_first_add_le_c_finite : c_first + 1 / 10^11 ≤ c_finite := by
  exact le_c_finite fun _ I ↦ c_first_add_mul_prophet_le_online I

/-- The same `10⁻¹¹` margin holds for independent nonnegative offers with
finite expected maximum, arriving in uniform order without replacement. -/
theorem General.c_first_add_mul_prophet_le_online (hn : 0 < n) (I : General.Instance n) :
    (c_first + 1 / 10^11) * General.prophet I ≤ General.online I := by
  exact transfer (fun _ J ↦ ProphetSeparation.c_first_add_mul_prophet_le_online J) hn I

/-- The general-law adaptive constant exceeds the best worst-case guarantee
of finite-support first-eligible rules by at least `10⁻¹¹`. -/
theorem c_first_add_le_c_adaptive : c_first + 1 / 10^11 ≤ c_adaptive := by
  rw [c_adaptive_eq_c_finite]
  exact c_first_add_le_c_finite

end ProphetSeparation

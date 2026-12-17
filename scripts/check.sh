#!/usr/bin/env bash
# Check the library, its axiom reports and the published adaptivity paper.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
python3 -IB -m unittest discover -s scripts -p test_check_papers.py
lake build --wfail
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/CheckEPTAS.lean
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/CheckSignCert.lean
log=$(mktemp)
trap 'rm -f -- "$log"' EXIT
lake env lean -DautoImplicit=false -DwarningAsError=true Verify.lean | tee "$log"
python3 -IB - "$log" <<'PY'
from pathlib import Path
import sys

sys.path.insert(0, "scripts")
from check_papers import check_reports, declarations

verified = declarations(Path("Verify.lean"))
if not declarations(Path("scripts/CheckSignCert.lean")) <= verified:
    sys.exit("The sign verifier contains unaudited declarations")
check_reports(Path(sys.argv[1]).read_text(), verified)
PY

readme=$(mktemp --suffix=.lean)
trap 'rm -f -- "$log" "$readme"' EXIT
python3 -IB - "$readme" <<'PY'
from pathlib import Path
import re
import sys

# Check the Lean statements and README before auditing the paper.
guarantees = Path("ProphetSeparation/Guarantees.lean").read_text()
calibration = Path("ProphetSeparation/Calibration/Result.lean").read_text()
ceiling = Path("ProphetSeparation/Upper/Ceiling.lean").read_text()
barrier = Path("ProphetSeparation/Barrier/Result.lean").read_text()
first = Path("ProphetSeparation/First.lean").read_text()
window = Path("ProphetSeparation/WindowStrong/Result.lean").read_text()
conflict = Path("ProphetSeparation/Conflict/Result.lean").read_text()
readme = Path("README.md").read_text()
checks = [
    ("theorem c_first_ge_720 : (720 : ℝ) / 1000 ≤ c_first :=" in calibration,
     "first-eligible lower bound"),
    ("theorem c_adaptive_ge_720 : (720 : ℝ) / 1000 ≤ c_adaptive :=" in calibration, "general lower bound"),
    ("0.720 ≤ `c_first` < 0.722260" in readme, "README first-eligible guarantee"),
    ("(720 / 1000) * General.prophet I ≤ General.online I" in guarantees,
     "720/1000 in calibrated_general"),
    ("c_finite < 722635386 / 10^9" in ceiling, "finite ceiling"),
    ("c_poisson ≤ 722635386 / 10^9" in ceiling, "Poisson ceiling"),
    ("7223 / 10000 * prophet instance8" in barrier, "first-eligible wall"),
    ("c_first < 7223 / 10000" in first, "first-eligible constant"),
    ("theorem c_first_lt_sharp : c_first < 0.72226 :=" in
     Path("ProphetSeparation/Sharp/Result.lean").read_text(), "two-named-label upper bound"),
    ("c_first ≤ 1439538050 / 1992992225" in first, "first-eligible bound"),
    ("theorem c_first_add_le_c_adaptive : c_first + 1 / 10^11 ≤ c_adaptive :=" in window, "uniform separation"),
    ("722716 / 10^6 * prophet instance8 ≤ online instance8" in conflict,
     "adaptive certificate"),
    ("> 416 / 10^6 * prophet instance8" in conflict, "normalized adaptive gap"),
    ("> 829 / 10^6" in conflict, "absolute adaptive gap"),
    ("`c_first` + 10⁻¹¹ ≤ C" in readme, "README margin"),
    ("| Uniform separation | c_first + 10⁻¹¹ ≤ C | "
     "[`c_first_add_mul_prophet_le_online`, `General.c_first_add_mul_prophet_le_online`, "
     "`c_first_add_le_c_finite`, `c_first_add_le_c_adaptive`]"
     "(ProphetSeparation/WindowStrong/Result.lean)" in readme, "README uniform separation"),
    (readme.startswith("# The prophet secretary constant exceeds every non-adaptive guarantee\n"),
     "README headline"),
]
failed = [label for ok, label in checks if not ok]
if failed:
    sys.exit(f"Headline mismatch: {failed}")

# No proof escapes in the sources.
bad = re.compile(r"\b(sorry|admit|native_decide)\b|^\s*axiom\s", re.M)
sources = sorted(Path("ProphetSeparation").rglob("*.lean"))
sources.extend(sorted(Path("scripts").glob("Check*.lean")))
for source in [Path("ProphetSeparation.lean"), *Path(".").glob("Verify*.lean"), *sources]:
    text = re.sub(r"/-.*?-/|--[^\n]*", "", source.read_text(), flags=re.S)
    if bad.search(text):
        sys.exit(f"Forbidden construct in {source}")

examples = re.findall(r"^```lean\n(.*?)^```$", readme, re.M | re.S)
if len(examples) != 1 or "import ProphetSeparation\n" not in examples[0]:
    sys.exit("Expected one Lean example in the README")
Path(sys.argv[1]).write_text(examples[0])
PY
lake env lean -DautoImplicit=false -DwarningAsError=true "$readme"
echo "README example compiles."

# The positional and sign APIs must coexist with Mathlib and Polynomial.
lake env lean -DautoImplicit=false -DwarningAsError=true --stdin <<'LEAN'
module
import Mathlib
import ProphetSeparation

open Polynomial ProphetSeparation ProphetSeparation.SignCert ProphetSeparation.Flags

#check C
example : (C : ℝ →+* Polynomial ℝ) = Polynomial.C := rfl
example : Flags.D 0 = c_first := D_zero
example : SignCert.Sign := sign
example : c_first + 1 / 10^11 ≤ c_adaptive := c_first_add_le_c_adaptive
example : c_adaptive = c_finite := c_adaptive_eq_c_finite
example : c_poisson ≤ 722635386 / 10^9 := poisson_ceiling

run_cmd do
  let env ← Lean.getEnv
  for decl in [``SignCert.E, ``SignCert.M, ``SignCert.F, ``SignCert.L, ``SignCert.D,
      ``SignCert.z, ``SignCert.v, ``SignCert.q, ``SignCert.len, ``SignCert.b₀, ``Flags.D,
      ``Flags.value] do
    unless Lean.isProtected env decl do
      throwError "{decl} exposes an unqualified short name"
LEAN
echo "The memory namespaces coexist with Mathlib."

python3 -IB - <<'PY'
from pathlib import Path
import sys

sys.path.insert(0, "scripts")
from check_papers import Paper, check_papers, declarations

audited = declarations(Path("Verify.lean"))

# All citations must be audited. Each numbered result needs its own row.
required = {
    "thm:wall": (
        "c_first_ge_720 c_first_bound c_first_lt c_first_lt_sharp "
        "Sharp.date_payment Sharp.benchmark "
        "Barrier.Example.payment Barrier.Example.benchmark first_eligible_barrier "
        "first_eligible_barrier_mixture Date.equivalence"),
    "thm:window": (
        "c_first_add_mul_prophet_le_online General.c_first_add_mul_prophet_le_online "
        "c_first_add_le_c_finite c_first_add_le_c_adaptive"),
    "thm:conflict": (
        "adaptive_lower conflict conflict_mixture conflict_absolute conflict_absolute_mixture"),
    "thm:bounds": "c_adaptive_ge_720 calibrated_general c_adaptive_eq_c_finite c_adaptive_lt poisson_ceiling",
    "prop:bellman": "optimal_reward General.online_eq_sSup General.optimal_reward",
    "prop:transfer": "transfer c_adaptive_eq_c_finite",
    "prop:pure": "pure_dominates position_guarantee le_c_first",
    "thm:dates": "Date.date_to_position Date.position_to_date Date.equivalence",
    "thm:credits": "Date.support Date.credits",
    "thm:sound": "Clock.earned_le_online Date.windows_select",
    "thm:exist": "Clock.windows_exist",
    "thm:clock": "Clock.of_clock Date.table_of_clock le_c_first le_c_finite",
    "lem:survival": "Clock.Schedule.survival_bound",
    "lem:gain": "Clock.Schedule.gain Clock.Schedule.knot_bound",
    "lem:chain": "Chain.partition",
    "lem:cal-table": "calibrated_first",
    "lem:upper": "Upper.Envelope.finite_le Upper.Envelope.poisson_le",
    "lem:deletion": "Barrier.deletion",
    "lem:suffix": "Barrier.run_bound",
    "lem:runs": "Conflict.adaptive Conflict.benchmark_upper",
    "lem:ws-normalize": "Wait.toWait",
    "lem:ws-seed": "Wait.Credits.seed",
    "lem:ws-heavy": "WindowStrong.heavy_share",
    "lem:ws-moderate": "WindowStrong.moderate_rivals",
    "lem:ws-cover": "WindowStrong.Core.cover",
    "lem:ws-type": "WindowStrong.Offer.charge_lower",
    "lem:ws-notight": "WindowStrong.no_tight",
}
# Independent audit of the memory results and their supporting proof steps.
memory_checks = set("""
PolyMemory.variance_eq PolyMemory.sq_expect PolyMemory.insert_sample PolyMemory.marked
PolyMemory.move_mem PolyMemory.transport PolyMemory.fiber_ne PolyMemory.first_sample
PolyMemory.variance_exchange PolyMemory.variance_delete PolyMemory.variance_marginal
PolyMemory.variance_self_bound PolyMemory.outside_sample PolyMemory.expect_prod_le_pow
PolyMemory.success_lower PolyMemory.expect_sample_sum PolyMemory.variance_groups
PolyMemory.variance_gains PolyMemory.prescribed PolyMemory.sequential_errors
PolyMemory.binomial_square PolyMemory.atom_bound PolyMemory.shift_atom PolyMemory.tolerance
PolyMemory.augmented_index PolyMemory.mem_orders PolyMemory.card_orders PolyMemory.tagged_cut
PolyMemory.positional_run PolyMemory.positional_policy PolyMemory.regret_of_positional
PolyMemory.relative_of_absolute PolyMemory.plant_regret PolyMemory.regret_of_planted
PolyMemory.bad_row PolyMemory.decode_eq PolyMemory.decode_loss PolyMemory.common_cut
PolyMemory.expect_orders PolyMemory.probeScore_nonneg PolyMemory.planted_orders PolyMemory.score_cut
PolyMemory.fixed_symmetry PolyMemory.continuation_bounds PolyMemory.switch_optimal
PolyMemory.designate_one PolyMemory.designate_many PolyMemory.designated_symmetry
PolyMemory.triangular PolyMemory.book_exists PolyMemory.design_exists PolyMemory.Design.hk
PolyMemory.Design.Qbound PolyMemory.Design.Qpos PolyMemory.Design.rate_pos
PolyMemory.Design.mesh_pos PolyMemory.Design.row_width PolyMemory.Design.load_eq
PolyMemory.Design.u_mem PolyMemory.Design.failure_bound PolyMemory.Design.x_bounds
PolyMemory.Design.separated PolyMemory.Design.data_gap PolyMemory.Design.v_mem
PolyMemory.Design.grid_mem PolyMemory.Design.rate_le PolyMemory.Design.word_exp
PolyMemory.Design.proper_gap PolyMemory.Design.coin_mean PolyMemory.Design.coin_failure
PolyMemory.Design.probe_mean PolyMemory.Design.success_mem PolyMemory.Design.rational_game
PolyMemory.Design.law_count PolyMemory.Design.row_sub PolyMemory.Design.pair_out
PolyMemory.Design.disjoint PolyMemory.Design.row_inj PolyMemory.Design.label_anchor
PolyMemory.Design.label_datum PolyMemory.Design.mem_anchors PolyMemory.Design.mem_population
PolyMemory.Design.prob_mem PolyMemory.Design.mark_mem PolyMemory.Design.query_data
PolyMemory.Design.off_probe PolyMemory.Design.query_realizes PolyMemory.Design.row_base
PolyMemory.Design.proper_base PolyMemory.Design.total_rate PolyMemory.Design.load_bound
PolyMemory.Design.probe_out PolyMemory.Design.all_zero PolyMemory.Design.group_datum
PolyMemory.Design.marked_data PolyMemory.Design.eligible_mem PolyMemory.Design.band_count
PolyMemory.Design.query_switch PolyMemory.Design.query_margin PolyMemory.Design.num_le
PolyMemory.Design.size_bound PolyMemory.Design.separated_query PolyMemory.Design.advice_eq
PolyMemory.Design.price_in_row PolyMemory.Design.finite_regret PolyMemory.rank_only_lower
PolyMemory.rank_only_relative
PolyMemory.rank_only_lower_seeded PolyMemory.rank_only_relative_seeded
WidthBarrier.memoryBound WidthBarrier.StripBound c_running SignCert.Sign
WidthBarrier.memoryBound_zero_one WidthBarrier.Controller.dateFree
Flags.D_le_memoryBound WidthBarrier.memoryBound_le_c_adaptive
Flags.running_deficit c_adaptive_le_c_running Flags.adaptive_deficit
WidthBarrier.refresh WidthBarrier.distinct_dates WidthBarrier.timedReward_liftPolicy
WidthBarrier.Controller.state_event WidthBarrier.fixed_admissible
WidthBarrier.Controller.integrable_payoff WidthBarrier.permute_dates
WidthBarrier.Controller.reward_eq_average WidthBarrier.Controller.reward_le_of_fixed_dates
WidthBarrier.Controller.reward_eq_of_fixed_dates WidthBarrier.Controller.reward_le_online
WidthBarrier.Controller.reward_nonneg WidthBarrier.Controller.reward_le_prophet
WidthBarrier.Controller.reward_embed WidthBarrier.seed_dominated WidthBarrier.controller_ratios
WidthBarrier.memoryBound_le WidthBarrier.coded_policy WidthBarrier.flag_inclusion
WidthBarrier.bellman_counts WidthBarrier.comparison_counts WidthBarrier.counter_implementation
WidthBarrier.scheduled_counters WidthBarrier.optimal_counters WidthBarrier.optimal_flags
WidthBarrier.one_bit WidthBarrier.TwoPopulations.types WidthBarrier.upper_budgets
WidthBarrier.bits_attained WidthBarrier.flags_attained WidthBarrier.budget_le
WidthBarrier.two_budget_le WidthBarrier.width_one WidthBarrier.predictor
WidthBarrier.predictor_randomized WidthBarrier.pending_mem WidthBarrier.count_mean
WidthBarrier.count_variance WidthBarrier.pending_charge WidthBarrier.unmatch
WidthBarrier.plant_measurable WidthBarrier.plant_injective WidthBarrier.paired_bound
WidthBarrier.sort_event WidthBarrier.prior_event WidthBarrier.disagreement_measurable
WidthBarrier.hidden_matching WidthBarrier.hidden_matching_average WidthBarrier.hybrid_path
WidthBarrier.revealed_le WidthBarrier.change_revealed WidthBarrier.following_integrable
WidthBarrier.payoff_integrable WidthBarrier.performance_integrable WidthBarrier.performance_identity
WidthBarrier.continuation_bounds WidthBarrier.endpoints_nonpos WidthBarrier.ordinary_performance
WidthBarrier.ordinary_mass WidthBarrier.change_eq_disagreement WidthBarrier.change_mul_eq_gain
WidthBarrier.near_estimate WidthBarrier.far_estimate WidthBarrier.strip_integral
WidthBarrier.seed_improvement WidthBarrier.X_meas WidthBarrier.Y_meas
WidthBarrier.threshold_measurable WidthBarrier.exposure_measurable WidthBarrier.survives_measurable
WidthBarrier.markTerm_measurable WidthBarrier.depletionTerm_measurable
WidthBarrier.accept_integrable WidthBarrier.exposure_integrable WidthBarrier.exposure_bounds
WidthBarrier.survives_bounds WidthBarrier.Slice.absolutelyContinuous WidthBarrier.mark_bound
WidthBarrier.mark_integrable WidthBarrier.depletion_bound WidthBarrier.depletion_integrable
WidthBarrier.depletion_iterated WidthBarrier.BaseGame.deficit_pos
WidthBarrier.SliceLimit.eventually_negative WidthBarrier.hard_family WidthBarrier.Obstruction.seeded
WidthBarrier.BaseGame.hard WidthBarrier.fixed_obstruction WidthBarrier.fixed_obstruction_adaptive
WidthBarrier.linear_obstruction WidthBarrier.joint_obstruction
WidthBarrier.joint_obstruction_adaptive WidthBarrier.memory_deficit
WidthBarrier.memory_deficit_adaptive WidthBarrier.matching_rates_of_three_le WidthBarrier.hard_of_strips
WidthBarrier.improvement_at WidthBarrier.strip_improvement WidthBarrier.subset_mean
WidthBarrier.centered_continuation WidthBarrier.sample_dates WidthBarrier.conditional_renew
WidthBarrier.suffix_renew WidthBarrier.continuation_subset WidthBarrier.average_future
WidthBarrier.renew_measurable WidthBarrier.renew_preserving WidthBarrier.renew_at_preserving
WidthBarrier.alive_error WidthBarrier.depletionConstant_nonneg WidthBarrier.reference_depletion
WidthBarrier.insertion WidthBarrier.pendingSet_card WidthBarrier.integrable_counts
WidthBarrier.count_moments WidthBarrier.full_rate WidthBarrier.full_rate_refined
WidthBarrier.aggregateConstant_pos WidthBarrier.erased_rate WidthBarrier.excess_rate
WidthBarrier.erased_excess WidthBarrier.suffix_mean_bound WidthBarrier.excess_refined
WidthBarrier.hazard_error WidthBarrier.maximumLaw_integral WidthBarrier.upgrade_integral
WidthBarrier.scaled_maximum WidthBarrier.damp_integrable WidthBarrier.damp_error
WidthBarrier.slice_expansion WidthBarrier.rate_error WidthBarrier.triangular
WidthBarrier.income_integrable WidthBarrier.alive_ac WidthBarrier.alive_mem
WidthBarrier.fixedReward_integrable WidthBarrier.alive_pre WidthBarrier.income_pre
WidthBarrier.excess_pre WidthBarrier.post_reward WidthBarrier.fixedReward_split
WidthBarrier.boundary_integral WidthBarrier.afterError_integrable WidthBarrier.pending_reward
WidthBarrier.excess_integrable WidthBarrier.beforeError_integrable WidthBarrier.suffixMean_error
WidthBarrier.correction_integrable WidthBarrier.correction_integral
WidthBarrier.reference_correction WidthBarrier.quiet_bounds WidthBarrier.quiet_ac
WidthBarrier.survival_ac WidthBarrier.survival_initial WidthBarrier.hazard_mul
WidthBarrier.survival_deriv WidthBarrier.hazard_deriv WidthBarrier.firstDensity_integrable
WidthBarrier.survival_hazard_integrable WidthBarrier.survival_exp WidthBarrier.after_sure
WidthBarrier.before_sure WidthBarrier.unrounded_cdf WidthBarrier.unrounded_prophet
WidthBarrier.upgrade_bounds WidthBarrier.prize_probability WidthBarrier.unrounded_prophet_error
WidthBarrier.grid_measurable WidthBarrier.grid_fixes WidthBarrier.grid_zero WidthBarrier.grid_error
WidthBarrier.grid_finite WidthBarrier.map_draws WidthBarrier.map_populations
WidthBarrier.map_prophet WidthBarrier.mapRecord_measurable WidthBarrier.Controller.simulate_reward
WidthBarrier.rounded_instance WidthBarrier.prizeChance_mem WidthBarrier.upgrade_prob
WidthBarrier.upgrade_ae WidthBarrier.upgrade_ordinary WidthBarrier.intensity_split
WidthBarrier.intensity_ac WidthBarrier.intensity_positive WidthBarrier.offerLaw_prob
WidthBarrier.cap_nonneg WidthBarrier.offerLaw_support WidthBarrier.offerLaw_range
WidthBarrier.offerLaw_finite WidthBarrier.Pools.special_ne WidthBarrier.Pools.background_ne
WidthBarrier.unrounded_populations WidthBarrier.ordinary_intensity WidthBarrier.total_intensity_on
WidthBarrier.total_intensity WidthBarrier.curve_slope WidthBarrier.curve_measurable
WidthBarrier.reference_borel WidthBarrier.reference_zero WidthBarrier.reference_prize
WidthBarrier.reference_ordinary WidthBarrier.construction_strips WidthBarrier.pools_exist
WidthBarrier.maxDensity_integrable WidthBarrier.atomless_of_positive WidthBarrier.singleton_null
WidthBarrier.maximumLaw_prob WidthBarrier.maximumLaw_cdf WidthBarrier.maximumLaw_positive_mass
WidthBarrier.maximumLaw_ae WidthBarrier.observeAt_preserving WidthBarrier.observeAt_ae
WidthBarrier.observeAt_integrable WidthBarrier.markAverage_integrable
WidthBarrier.integrate_observation WidthBarrier.byStatus_integral WidthBarrier.observation_strips
WidthBarrier.ordinary_strips WidthBarrier.observeAt_measurable WidthBarrier.statusTest_mem
WidthBarrier.statusTest_measurable WidthBarrier.byStatus_gain WidthBarrier.status_matching
WidthBarrier.predictor_small WidthBarrier.Schedule.program WidthBarrier.Schedule.imbalance_zero
WidthBarrier.Schedule.imbalance_le WidthBarrier.Schedule.imbalance_small WidthBarrier.flagBudget_le
WidthBarrier.counterBudget_le WidthBarrier.upper_rates WidthBarrier.ignore_free
WidthBarrier.Obstruction.bound WidthBarrier.HardParameters.all_sizes
WidthBarrier.HardParameters.joint_gap WidthBarrier.HardParameters.joint_gap_adaptive
WidthBarrier.HardParameters.consequences WidthBarrier.HardParameters.consequences_adaptive
WidthBarrier.HardParameters.fraction_pos WidthBarrier.HardParameters.fixed_size
WidthBarrier.HardParameters.floor_regime WidthBarrier.HardParameters.fixed_shortfall
WidthBarrier.HardParameters.linear_gap WidthBarrier.HardParameters.linear_gap_adaptive
WidthBarrier.HardParameters.lower_budgets WidthBarrier.budget_rates
WidthBarrier.HardParameters.matching_rates WidthBarrier.HardParameters.two_rates
WidthBarrier.HardParameters.law_rates RunningGame.firstMoment_nonneg RunningGame.response_integrable
RunningGame.response_mono RunningGame.response_bounds RunningGame.response_continuous
RunningGame.factor RunningGame.firstEvent_continuous RunningGame.alone_continuous
RunningGame.pending_continuous RunningGame.firstEvent_linear RunningGame.firstEvent_le_linear
RunningGame.rate_nonneg RunningGame.truncation_bounds RunningGame.alone_bdd RunningGame.pending_bdd
RunningGame.X_bounds RunningGame.weighted_bounds RunningGame.Y_bounds
RunningGame.benchmark_integrable runningRatios_nonempty runningRatios_nonneg c_running_isGLB
c_running_nonneg c_running_le RunningGame.alone_limit RunningGame.pending_limit
RunningGame.alone_equation RunningGame.pending_equation RunningGame.X_deriv
RunningGame.weighted_deriv RunningGame.X_mono RunningGame.X_zero RunningGame.weighted_zero
RunningGame.Y_continuous RunningGame.weighted_eq RunningGame.scale_response RunningGame.Y_mono
RunningGame.growth_eq RunningGame.growth_continuous RunningGame.pendingGrowth_continuous
RunningGame.weighted_growth RunningGame.X_integral RunningGame.weighted_integral
RunningGame.X_reverse_ac RunningGame.weighted_reverse_ac RunningGame.post_product_ac
RunningGame.pre_product_ac RunningGame.post_balance RunningGame.pre_balance
WidthBarrier.pending_weight WidthBarrier.survival_weight WidthBarrier.weighted_error
WidthBarrier.Test.rate_integrable WidthBarrier.Test.payment_integrable WidthBarrier.Test.rate_nonneg
WidthBarrier.Test.miss_bounds WidthBarrier.Test.noHit_bounds WidthBarrier.Test.noHit_measurable
WidthBarrier.Test.noHit_integrable WidthBarrier.Test.miss_integral WidthBarrier.Test.survival_eq
WidthBarrier.Test.paymentAt_integrable WidthBarrier.Test.paymentAt_integral
WidthBarrier.Test.firstPayment_integral WidthBarrier.Test.terminal_miss
WidthBarrier.Test.terminal_hit WidthBarrier.Test.terminal_integral WidthBarrier.payoff_suffix
WidthBarrier.following_suffix WidthBarrier.suffix_congr WidthBarrier.reference_average
WidthBarrier.suffix_measurable WidthBarrier.suffix_bound WidthBarrier.futurePay_integrable
WidthBarrier.massBound_one WidthBarrier.testBound_one WidthBarrier.threshold_bounds
WidthBarrier.Large.pos WidthBarrier.Large.bg_pos WidthBarrier.fixedTest_ordinary
WidthBarrier.residual_ac WidthBarrier.residual_mass WidthBarrier.Probe.integral_on
WidthBarrier.Probe.integral_maximum WidthBarrier.Probe.special_eq WidthBarrier.Probe.background_eq
WidthBarrier.unrounded_positiveQuiet WidthBarrier.unrounded_correction WidthBarrier.Large.quiet
WidthBarrier.special_quiet WidthBarrier.background_quiet WidthBarrier.labelConstant_nonneg
WidthBarrier.special_scale WidthBarrier.special_unit WidthBarrier.special_error
WidthBarrier.background_error WidthBarrier.arrival_ae WidthBarrier.surplus_ae
WidthBarrier.quiet_approx WidthBarrier.special_surplus WidthBarrier.SliceLimit.toBaseGame
WidthBarrier.running_competitor WidthBarrier.capped_optimum
WidthBarrier.stream_clock WidthBarrier.stream_bound WidthBarrier.lowerSlopes
WidthBarrier.Variation.Move.online_lim WidthBarrier.Variation.response_eq_score
WidthBarrier.Variation.response_price
WidthBarrier.optimum_exists WidthBarrier.bottom_geometry
WidthBarrier.Optimum.crossings WidthBarrier.Variation.stationary
WidthBarrier.RowGeometry.rows WidthBarrier.shrinking_slices
WidthBarrier.sliceLimit_nonempty WidthBarrier.baseGame_nonempty
WidthBarrier.hard_family_running WidthBarrier.memory_deficit_running
WidthBarrier.joint_obstruction_running WidthBarrier.memory_deficit_of_comparison
WidthBarrier.joint_obstruction_of_comparison WidthBarrier.matching_rates_of_comparison
Online.Phase.Sparse.code Online.Phase.Profile.memory Online.Phase.Group.variance
Online.Phase.Market.interchange Online.Phase.Market.charges Online.Phase.Market.boundary_variance
Online.Phase.Market.risk_step Online.Phase.Reset.bound Online.Phase.Market.geometric
Online.Phase.Market.registry Online.Phase.Market.implement Online.Phase.Market.phase
Online.Phase.Market.terminal Online.Phase.Market.compose Online.Phase.Market.performance
Online.polyBits_le Online.poly_upper
Online.Direct.exists_controller_ge_of_directBits Online.Direct.directBits_le
Online.Direct.Horizon.short
Online.Direct.Game.swaps
Online.Direct.covariance Online.Direct.phase_loss Online.Direct.Plan.action_total
Online.Direct.Plan.ideal
Online.Direct.Plan.encoding Online.Direct.Plan.guarantee
Online.Direct.Plan.controller
Online.sure_strip Online.two_law_regret Online.one_law_bits Online.fixed_law_bits
Online.sufficientDateFree Online.sufficientDateFree.sufficient Online.fixed_law_bits_of_regret
EPTAS.compile_spec EPTAS.compile_cost EPTAS.eptas EPTAS.computed_eptas
Online.total_gain Online.Sample.first Online.Sample.second Online.Sample.deviation Online.Sample.miss
Online.Market.deletion Online.Market.average Online.Market.compare Online.Market.upper
Online.Market.legal Online.Market.weighted_row Online.Market.realized Online.Market.error
Online.Scan.quantile Online.Scan.select Online.Market.reserve Online.Market.parameters
Online.Market.payoff Online.table Online.Market.symmetric Online.Market.counters Online.exact_counts
Online.exists_controller_ge_of_lawTypes
Online.Six.online_eq Online.Six.accounting Online.Six.collision Online.Six.fixed_reward
Online.Six.bit_loss Online.Six.three_loss Online.Six.bit_upper Online.Six.bit_attains
Online.Six.three_attains Online.Six.reward_add_gap_le_online
SignCert.sign SignCert.Checker.check_sound SignCert.Checker.sign_of_check
SignCert.Checker.certificate_ok
SignCert.depletion_neg
Flags.value_nonempty Flags.value_nonneg Flags.ratios_exist
Flags.value_le_online Flags.online_le_prophet Flags.value_le_prophet Flags.c_le_one
Flags.Prices.exists_cover Flags.Prices.prophet_sum Flags.Prices.proxy_sum
Flags.proxy_le Flags.exists_proxy_bounds Flags.Board.dominates Flags.Board.bellman_eq
Flags.Board.comparison Flags.Board.schedule Flags.reward_scheduled Flags.padding_bound
Flags.witness Flags.exists_scheduled Flags.exists_refined Flags.Rule.admissible
Flags.rounded_play Flags.transfer Flags.le_D Flags.c_adaptive_div_le_D Flags.c_adaptive_div_le_D_refined
Flags.zero_policy_iff Flags.D_mul_prophet_le_value Flags.D_zero
Flags.Example.original Flags.proxy_sharp Flags.sharpBound_limit
OneFlag.flag_eq OneFlag.flag_exact OneFlag.flag_lower
OneFlag.flag_pos OneFlag.flag_optimal OneFlag.payment
OneFlag.margin OneFlag.strict OneFlag.mixture_le
OneFlag.mixture OneFlag.sSup_payments_le OneFlag.sup_lt_flag
OneFlag.online_pos OneFlag.sup_lt_online OneFlag.sup_ratio
""".split())

supporting = set("""
Sharp.in_class Sharp.interpolate Sharp.Market.ceiling
adaptive_separation_mixture calibrated calibrated_le_c_finite finite_ceiling reward_le_online
General.reward_le_online General.optimal_admissible exists_best_table position_endpoint
c_first_eq_sInf Date.many_bins Date.simultaneous Date.dominates Date.multipliers border
exists_prophet_selector Clock.floor_inactive Clock.Schedule.balance Clock.classical_bound
Date.classical_le_c_first Clock.Schedule.progress_eq Calibration.priority_pay
Calibration.time_eq_integral Calibration.speed_le_upper
Calibration.Moment.Envelope.increment Calibration.Grid.nominal_plan
Calibration.Grid.availability_lower Calibration.Grid.prices_book
Calibration.Slice.Direction.formula Calibration.Grid.menu Calibration.Plan.bound
Calibration.integral_speed_lt_one Calibration.fits Calibration.table_of_time
Upper.Matched.finite_ratio Barrier.Piece.to_bound Barrier.uniform
Conflict.action_valid Conflict.finish_le
Wait.waitVol_le_time_mul_reachVol Wait.wait_le_bonus Wait.cap_wait_le Wait.gap_eq
Wait.sum_charge Wait.getCredits WindowStrong.prepend WindowStrong.Certificate.checked
WindowStrong.Certificate.certified WindowStrong.knot_cost WindowStrong.time_bound
WindowStrong.Certificate.time_sum Wait.drops Wait.WaitTight.intensity_lt
Wait.WaitTight.bins Wait.WaitTight.wait_lower Wait.WaitTight.early_live Wait.whole_band
Wait.Seed.rejections WindowStrong.low_tail WindowStrong.high_tail Wait.posteriorTransport
Wait.gap_omit Wait.insertion Wait.cross_seed WindowStrong.startup WindowStrong.terminal
Wait.fork WindowStrong.no_tight_finite Window.prophet_scale Window.online_scale
""".split())

adaptivity = Paper(
    "adaptivity", Path("paper/prophet-secretary-adaptivity.tex"), required, supporting,
    phrases=(r"\newcommand{\Clowfrac}{720/1000}", r"\newcommand{\Cupper}{0.722635386}",
              r"\newcommand{\FirstUpper}{0.722260}", r"\newcommand{\Wall}{0.7223}",
              r"\newcommand{\Margin}{10^{-11}}"),
    counts=(27, 112),
)
check_papers([adaptivity], audited, memory_checks, [Path("paper")])
PY

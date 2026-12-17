module

import ProphetSeparation
import ProphetSeparation.SignCert.Replay
import ProphetSeparation.WidthBarrier.Existence.Bracket
import ProphetSeparation.WidthBarrier.Existence.Compact
import ProphetSeparation.WidthBarrier.Existence.Rank
import ProphetSeparation.WidthBarrier.Existence.Stationarity
import ProphetSeparation.WidthBarrier.Existence.Stream
import ProphetSeparation.WidthBarrier.Existence.StreamClock
meta import Lean

/-! # Paper I · Adaptivity

First-eligible bounds, separation and the adaptive benchmark -/

#print axioms ProphetSeparation.c_first_ge_720
#print axioms ProphetSeparation.c_first_bound
#print axioms ProphetSeparation.c_first_lt
#print axioms ProphetSeparation.c_first_lt_sharp
#print axioms ProphetSeparation.Sharp.date_payment
#print axioms ProphetSeparation.Sharp.benchmark
#print axioms ProphetSeparation.Sharp.in_class
#print axioms ProphetSeparation.Sharp.interpolate
#print axioms ProphetSeparation.Sharp.Market.ceiling
#print axioms ProphetSeparation.first_eligible_barrier
#print axioms ProphetSeparation.first_eligible_barrier_mixture
#print axioms ProphetSeparation.Date.equivalence
#print axioms ProphetSeparation.c_first_add_mul_prophet_le_online
#print axioms ProphetSeparation.General.c_first_add_mul_prophet_le_online
#print axioms ProphetSeparation.c_first_add_le_c_finite
#print axioms ProphetSeparation.c_first_add_le_c_adaptive
#print axioms ProphetSeparation.adaptive_lower
#print axioms ProphetSeparation.conflict
#print axioms ProphetSeparation.conflict_mixture
#print axioms ProphetSeparation.conflict_absolute
#print axioms ProphetSeparation.conflict_absolute_mixture
#print axioms ProphetSeparation.adaptive_separation_mixture
#print axioms ProphetSeparation.c_adaptive_ge_720
#print axioms ProphetSeparation.calibrated
#print axioms ProphetSeparation.calibrated_le_c_finite
#print axioms ProphetSeparation.calibrated_general
#print axioms ProphetSeparation.c_adaptive_eq_c_finite
#print axioms ProphetSeparation.finite_ceiling
#print axioms ProphetSeparation.c_adaptive_lt
#print axioms ProphetSeparation.poisson_ceiling

/-! Optimal stopping, transfers and positions -/

#print axioms ProphetSeparation.reward_le_online
#print axioms ProphetSeparation.optimal_reward
#print axioms ProphetSeparation.General.reward_le_online
#print axioms ProphetSeparation.General.optimal_reward
#print axioms ProphetSeparation.General.online_eq_sSup
#print axioms ProphetSeparation.General.optimal_admissible
#print axioms ProphetSeparation.transfer
#print axioms ProphetSeparation.pure_dominates
#print axioms ProphetSeparation.position_guarantee
#print axioms ProphetSeparation.le_c_first
#print axioms ProphetSeparation.exists_best_table
#print axioms ProphetSeparation.position_endpoint
#print axioms ProphetSeparation.c_first_eq_sInf

/-! Dates, windows and calibration -/

#print axioms ProphetSeparation.Date.date_to_position
#print axioms ProphetSeparation.Date.position_to_date
#print axioms ProphetSeparation.Date.many_bins
#print axioms ProphetSeparation.Date.support
#print axioms ProphetSeparation.Date.simultaneous
#print axioms ProphetSeparation.Date.dominates
#print axioms ProphetSeparation.Date.multipliers
#print axioms ProphetSeparation.Date.credits
#print axioms ProphetSeparation.border
#print axioms ProphetSeparation.exists_prophet_selector
#print axioms ProphetSeparation.Clock.earned_le_online
#print axioms ProphetSeparation.Date.windows_select
#print axioms ProphetSeparation.Clock.windows_exist
#print axioms ProphetSeparation.Clock.floor_inactive
#print axioms ProphetSeparation.Clock.of_clock
#print axioms ProphetSeparation.Date.table_of_clock
#print axioms ProphetSeparation.le_c_finite
#print axioms ProphetSeparation.Clock.Schedule.balance
#print axioms ProphetSeparation.Clock.classical_bound
#print axioms ProphetSeparation.Date.classical_le_c_first
#print axioms ProphetSeparation.Clock.Schedule.survival_bound
#print axioms ProphetSeparation.Clock.Schedule.progress_eq
#print axioms ProphetSeparation.Clock.Schedule.gain
#print axioms ProphetSeparation.Clock.Schedule.knot_bound
#print axioms ProphetSeparation.Chain.partition
#print axioms ProphetSeparation.Calibration.priority_pay
#print axioms ProphetSeparation.Calibration.time_eq_integral
#print axioms ProphetSeparation.Calibration.speed_le_upper
#print axioms ProphetSeparation.Calibration.Moment.Envelope.increment
#print axioms ProphetSeparation.Calibration.Grid.nominal_plan
#print axioms ProphetSeparation.Calibration.Grid.availability_lower
#print axioms ProphetSeparation.Calibration.Grid.prices_book
#print axioms ProphetSeparation.Calibration.Slice.Direction.formula
#print axioms ProphetSeparation.Calibration.Grid.menu
#print axioms ProphetSeparation.Calibration.Plan.bound
#print axioms ProphetSeparation.Calibration.integral_speed_lt_one
#print axioms ProphetSeparation.Calibration.fits
#print axioms ProphetSeparation.Calibration.table_of_time
#print axioms ProphetSeparation.calibrated_first

/-! Upper bounds and finite examples -/

#print axioms ProphetSeparation.Upper.Envelope.poisson_le
#print axioms ProphetSeparation.Upper.Envelope.finite_le
#print axioms ProphetSeparation.Upper.Matched.finite_ratio
#print axioms ProphetSeparation.Barrier.deletion
#print axioms ProphetSeparation.Barrier.run_bound
#print axioms ProphetSeparation.Barrier.Piece.to_bound
#print axioms ProphetSeparation.Barrier.uniform
#print axioms ProphetSeparation.Barrier.Example.payment
#print axioms ProphetSeparation.Barrier.Example.benchmark
#print axioms ProphetSeparation.Conflict.adaptive
#print axioms ProphetSeparation.Conflict.benchmark_upper
#print axioms ProphetSeparation.Conflict.action_valid
#print axioms ProphetSeparation.Conflict.finish_le

/-! Uniform separation -/

#print axioms ProphetSeparation.Wait.waitVol_le_time_mul_reachVol
#print axioms ProphetSeparation.Wait.wait_le_bonus
#print axioms ProphetSeparation.Wait.cap_wait_le
#print axioms ProphetSeparation.Wait.toWait
#print axioms ProphetSeparation.Wait.gap_eq
#print axioms ProphetSeparation.Wait.sum_charge
#print axioms ProphetSeparation.Wait.getCredits
#print axioms ProphetSeparation.Wait.Credits.seed
#print axioms ProphetSeparation.WindowStrong.prepend
#print axioms ProphetSeparation.WindowStrong.Certificate.checked
#print axioms ProphetSeparation.WindowStrong.Certificate.certified
#print axioms ProphetSeparation.WindowStrong.knot_cost
#print axioms ProphetSeparation.WindowStrong.time_bound
#print axioms ProphetSeparation.WindowStrong.Certificate.time_sum
#print axioms ProphetSeparation.WindowStrong.heavy_share
#print axioms ProphetSeparation.Wait.drops
#print axioms ProphetSeparation.Wait.WaitTight.intensity_lt
#print axioms ProphetSeparation.Wait.WaitTight.bins
#print axioms ProphetSeparation.Wait.WaitTight.wait_lower
#print axioms ProphetSeparation.Wait.WaitTight.early_live
#print axioms ProphetSeparation.Wait.whole_band
#print axioms ProphetSeparation.Wait.Seed.rejections
#print axioms ProphetSeparation.WindowStrong.low_tail
#print axioms ProphetSeparation.WindowStrong.high_tail
#print axioms ProphetSeparation.WindowStrong.moderate_rivals
#print axioms ProphetSeparation.WindowStrong.Core.cover
#print axioms ProphetSeparation.Wait.posteriorTransport
#print axioms ProphetSeparation.Wait.gap_omit
#print axioms ProphetSeparation.Wait.insertion
#print axioms ProphetSeparation.Wait.cross_seed
#print axioms ProphetSeparation.WindowStrong.startup
#print axioms ProphetSeparation.WindowStrong.terminal
#print axioms ProphetSeparation.Wait.fork
#print axioms ProphetSeparation.WindowStrong.Offer.charge_lower
#print axioms ProphetSeparation.WindowStrong.no_tight
#print axioms ProphetSeparation.WindowStrong.no_tight_finite
#print axioms ProphetSeparation.Window.prophet_scale
#print axioms ProphetSeparation.Window.online_scale

/-! # Paper II · Memory

One flag and the competitive guarantee with k flags -/

#print axioms ProphetSeparation.OneFlag.flag_eq
#print axioms ProphetSeparation.OneFlag.flag_exact
#print axioms ProphetSeparation.OneFlag.flag_lower
#print axioms ProphetSeparation.OneFlag.flag_pos
#print axioms ProphetSeparation.OneFlag.flag_optimal
#print axioms ProphetSeparation.OneFlag.payment
#print axioms ProphetSeparation.OneFlag.margin
#print axioms ProphetSeparation.OneFlag.strict
#print axioms ProphetSeparation.OneFlag.mixture_le
#print axioms ProphetSeparation.OneFlag.mixture
#print axioms ProphetSeparation.OneFlag.sSup_payments_le
#print axioms ProphetSeparation.OneFlag.sup_lt_flag
#print axioms ProphetSeparation.OneFlag.online_pos
#print axioms ProphetSeparation.OneFlag.sup_lt_online
#print axioms ProphetSeparation.OneFlag.sup_ratio

#print axioms ProphetSeparation.Flags.value_nonempty
#print axioms ProphetSeparation.Flags.value_nonneg
#print axioms ProphetSeparation.Flags.ratios_exist
#print axioms ProphetSeparation.Flags.value_le_online
#print axioms ProphetSeparation.Flags.online_le_prophet
#print axioms ProphetSeparation.Flags.value_le_prophet
#print axioms ProphetSeparation.Flags.c_le_one
#print axioms ProphetSeparation.Flags.Prices.exists_cover
#print axioms ProphetSeparation.Flags.Prices.prophet_sum
#print axioms ProphetSeparation.Flags.Prices.proxy_sum
#print axioms ProphetSeparation.Flags.proxy_le
#print axioms ProphetSeparation.Flags.exists_proxy_bounds
#print axioms ProphetSeparation.Flags.Board.dominates
#print axioms ProphetSeparation.Flags.Board.bellman_eq
#print axioms ProphetSeparation.Flags.Board.comparison
#print axioms ProphetSeparation.Flags.Board.schedule
#print axioms ProphetSeparation.Flags.reward_scheduled
#print axioms ProphetSeparation.Flags.padding_bound
#print axioms ProphetSeparation.Flags.witness
#print axioms ProphetSeparation.Flags.exists_scheduled
#print axioms ProphetSeparation.Flags.exists_refined
#print axioms ProphetSeparation.Flags.Rule.admissible
#print axioms ProphetSeparation.Flags.rounded_play
#print axioms ProphetSeparation.Flags.transfer
#print axioms ProphetSeparation.Flags.le_D
#print axioms ProphetSeparation.Flags.zero_policy_iff
#print axioms ProphetSeparation.Flags.D_mul_prophet_le_value
#print axioms ProphetSeparation.Flags.D_zero
#print axioms ProphetSeparation.Flags.c_adaptive_div_le_D
#print axioms ProphetSeparation.Flags.c_adaptive_div_le_D_refined
#print axioms ProphetSeparation.Flags.Example.original
#print axioms ProphetSeparation.Flags.proxy_sharp
#print axioms ProphetSeparation.Flags.sharpBound_limit

/-! The depletion sign certificate -/

#print axioms ProphetSeparation.SignCert.sign
#print axioms ProphetSeparation.SignCert.depletion_neg
#print axioms ProphetSeparation.SignCert.Checker.check_sound
#print axioms ProphetSeparation.SignCert.Checker.sign_of_check
#print axioms ProphetSeparation.SignCert.Checker.certificate_ok

/-! Approximating the online optimum -/

#print axioms ProphetSeparation.Online.Six.online_eq
#print axioms ProphetSeparation.Online.Six.accounting
#print axioms ProphetSeparation.Online.Six.collision
#print axioms ProphetSeparation.Online.Six.fixed_reward
#print axioms ProphetSeparation.Online.Six.bit_loss
#print axioms ProphetSeparation.Online.Six.three_loss
#print axioms ProphetSeparation.Online.Six.bit_upper
#print axioms ProphetSeparation.Online.Six.bit_attains
#print axioms ProphetSeparation.Online.Six.three_attains
#print axioms ProphetSeparation.Online.Six.reward_add_gap_le_online

#print axioms ProphetSeparation.Online.total_gain
#print axioms ProphetSeparation.Online.Sample.first
#print axioms ProphetSeparation.Online.Sample.second
#print axioms ProphetSeparation.Online.Sample.deviation
#print axioms ProphetSeparation.Online.Sample.miss
#print axioms ProphetSeparation.Online.Market.deletion
#print axioms ProphetSeparation.Online.Market.average
#print axioms ProphetSeparation.Online.Market.compare
#print axioms ProphetSeparation.Online.Market.upper
#print axioms ProphetSeparation.Online.Market.legal
#print axioms ProphetSeparation.Online.Market.weighted_row
#print axioms ProphetSeparation.Online.Market.realized
#print axioms ProphetSeparation.Online.Market.error
#print axioms ProphetSeparation.Online.Scan.quantile
#print axioms ProphetSeparation.Online.Scan.select
#print axioms ProphetSeparation.Online.Market.reserve
#print axioms ProphetSeparation.Online.Market.parameters
#print axioms ProphetSeparation.Online.Market.payoff
#print axioms ProphetSeparation.Online.table
#print axioms ProphetSeparation.Online.Market.symmetric
#print axioms ProphetSeparation.Online.Market.counters
#print axioms ProphetSeparation.Online.exact_counts
#print axioms ProphetSeparation.Online.exists_controller_ge_of_lawTypes

#print axioms ProphetSeparation.Online.Phase.Sparse.code
#print axioms ProphetSeparation.Online.Phase.Profile.memory
#print axioms ProphetSeparation.Online.Phase.Group.variance
#print axioms ProphetSeparation.Online.Phase.Market.interchange
#print axioms ProphetSeparation.Online.Phase.Market.charges
#print axioms ProphetSeparation.Online.Phase.Market.boundary_variance
#print axioms ProphetSeparation.Online.Phase.Market.risk_step
#print axioms ProphetSeparation.Online.Phase.Reset.bound
#print axioms ProphetSeparation.Online.Phase.Market.geometric
#print axioms ProphetSeparation.Online.Phase.Market.registry
#print axioms ProphetSeparation.Online.Phase.Market.implement
#print axioms ProphetSeparation.Online.Phase.Market.phase
#print axioms ProphetSeparation.Online.Phase.Market.terminal
#print axioms ProphetSeparation.Online.Phase.Market.compose
#print axioms ProphetSeparation.Online.Phase.Market.performance
#print axioms ProphetSeparation.Online.polyBits_le
#print axioms ProphetSeparation.Online.poly_upper
#print axioms ProphetSeparation.Online.Direct.exists_controller_ge_of_directBits
#print axioms ProphetSeparation.Online.Direct.directBits_le
#print axioms ProphetSeparation.Online.Direct.Horizon.short
#print axioms ProphetSeparation.Online.Direct.Game.swaps
#print axioms ProphetSeparation.Online.Direct.covariance
#print axioms ProphetSeparation.Online.Direct.phase_loss
#print axioms ProphetSeparation.Online.Direct.Plan.action_total
#print axioms ProphetSeparation.Online.Direct.Plan.ideal
#print axioms ProphetSeparation.Online.Direct.Plan.encoding
#print axioms ProphetSeparation.Online.Direct.Plan.guarantee
#print axioms ProphetSeparation.Online.sure_strip
#print axioms ProphetSeparation.Online.two_law_regret
#print axioms ProphetSeparation.Online.sufficientDateFree
#print axioms ProphetSeparation.Online.sufficientDateFree.sufficient
#print axioms ProphetSeparation.Online.fixed_law_bits_of_regret
#print axioms ProphetSeparation.Online.Direct.Plan.controller
#print axioms ProphetSeparation.Online.one_law_bits
#print axioms ProphetSeparation.Online.fixed_law_bits

/-! Compiling a flags-only policy and a value interval -/

#print axioms ProphetSeparation.EPTAS.compile_spec
#print axioms ProphetSeparation.EPTAS.compile_cost
#print axioms ProphetSeparation.EPTAS.eptas
#print axioms ProphetSeparation.EPTAS.computed_eptas

/-! Finite instances requiring many states -/

#print axioms ProphetSeparation.PolyMemory.variance_eq
#print axioms ProphetSeparation.PolyMemory.sq_expect
#print axioms ProphetSeparation.PolyMemory.insert_sample
#print axioms ProphetSeparation.PolyMemory.marked
#print axioms ProphetSeparation.PolyMemory.move_mem
#print axioms ProphetSeparation.PolyMemory.transport
#print axioms ProphetSeparation.PolyMemory.fiber_ne
#print axioms ProphetSeparation.PolyMemory.first_sample
#print axioms ProphetSeparation.PolyMemory.variance_exchange
#print axioms ProphetSeparation.PolyMemory.variance_delete
#print axioms ProphetSeparation.PolyMemory.variance_marginal
#print axioms ProphetSeparation.PolyMemory.variance_self_bound
#print axioms ProphetSeparation.PolyMemory.outside_sample
#print axioms ProphetSeparation.PolyMemory.expect_prod_le_pow
#print axioms ProphetSeparation.PolyMemory.success_lower
#print axioms ProphetSeparation.PolyMemory.expect_sample_sum
#print axioms ProphetSeparation.PolyMemory.variance_groups
#print axioms ProphetSeparation.PolyMemory.variance_gains
#print axioms ProphetSeparation.PolyMemory.prescribed
#print axioms ProphetSeparation.PolyMemory.sequential_errors
#print axioms ProphetSeparation.PolyMemory.binomial_square
#print axioms ProphetSeparation.PolyMemory.atom_bound
#print axioms ProphetSeparation.PolyMemory.shift_atom
#print axioms ProphetSeparation.PolyMemory.tolerance
#print axioms ProphetSeparation.PolyMemory.augmented_index
#print axioms ProphetSeparation.PolyMemory.mem_orders
#print axioms ProphetSeparation.PolyMemory.card_orders
#print axioms ProphetSeparation.PolyMemory.tagged_cut
#print axioms ProphetSeparation.PolyMemory.positional_run
#print axioms ProphetSeparation.PolyMemory.positional_policy
#print axioms ProphetSeparation.PolyMemory.regret_of_positional
#print axioms ProphetSeparation.PolyMemory.relative_of_absolute
#print axioms ProphetSeparation.PolyMemory.plant_regret
#print axioms ProphetSeparation.PolyMemory.regret_of_planted
#print axioms ProphetSeparation.PolyMemory.bad_row
#print axioms ProphetSeparation.PolyMemory.decode_eq
#print axioms ProphetSeparation.PolyMemory.decode_loss
#print axioms ProphetSeparation.PolyMemory.common_cut
#print axioms ProphetSeparation.PolyMemory.expect_orders
#print axioms ProphetSeparation.PolyMemory.probeScore_nonneg
#print axioms ProphetSeparation.PolyMemory.planted_orders
#print axioms ProphetSeparation.PolyMemory.score_cut
#print axioms ProphetSeparation.PolyMemory.fixed_symmetry
#print axioms ProphetSeparation.PolyMemory.continuation_bounds
#print axioms ProphetSeparation.PolyMemory.switch_optimal
#print axioms ProphetSeparation.PolyMemory.designate_one
#print axioms ProphetSeparation.PolyMemory.designate_many
#print axioms ProphetSeparation.PolyMemory.designated_symmetry
#print axioms ProphetSeparation.PolyMemory.triangular
#print axioms ProphetSeparation.PolyMemory.book_exists
#print axioms ProphetSeparation.PolyMemory.design_exists
#print axioms ProphetSeparation.PolyMemory.Design.hk
#print axioms ProphetSeparation.PolyMemory.Design.Qbound
#print axioms ProphetSeparation.PolyMemory.Design.Qpos
#print axioms ProphetSeparation.PolyMemory.Design.rate_pos
#print axioms ProphetSeparation.PolyMemory.Design.mesh_pos
#print axioms ProphetSeparation.PolyMemory.Design.row_width
#print axioms ProphetSeparation.PolyMemory.Design.load_eq
#print axioms ProphetSeparation.PolyMemory.Design.u_mem
#print axioms ProphetSeparation.PolyMemory.Design.failure_bound
#print axioms ProphetSeparation.PolyMemory.Design.x_bounds
#print axioms ProphetSeparation.PolyMemory.Design.separated
#print axioms ProphetSeparation.PolyMemory.Design.data_gap
#print axioms ProphetSeparation.PolyMemory.Design.v_mem
#print axioms ProphetSeparation.PolyMemory.Design.grid_mem
#print axioms ProphetSeparation.PolyMemory.Design.rate_le
#print axioms ProphetSeparation.PolyMemory.Design.word_exp
#print axioms ProphetSeparation.PolyMemory.Design.proper_gap
#print axioms ProphetSeparation.PolyMemory.Design.coin_mean
#print axioms ProphetSeparation.PolyMemory.Design.coin_failure
#print axioms ProphetSeparation.PolyMemory.Design.probe_mean
#print axioms ProphetSeparation.PolyMemory.Design.success_mem
#print axioms ProphetSeparation.PolyMemory.Design.rational_game
#print axioms ProphetSeparation.PolyMemory.Design.law_count
#print axioms ProphetSeparation.PolyMemory.Design.row_sub
#print axioms ProphetSeparation.PolyMemory.Design.pair_out
#print axioms ProphetSeparation.PolyMemory.Design.disjoint
#print axioms ProphetSeparation.PolyMemory.Design.row_inj
#print axioms ProphetSeparation.PolyMemory.Design.label_anchor
#print axioms ProphetSeparation.PolyMemory.Design.label_datum
#print axioms ProphetSeparation.PolyMemory.Design.mem_anchors
#print axioms ProphetSeparation.PolyMemory.Design.mem_population
#print axioms ProphetSeparation.PolyMemory.Design.prob_mem
#print axioms ProphetSeparation.PolyMemory.Design.mark_mem
#print axioms ProphetSeparation.PolyMemory.Design.query_data
#print axioms ProphetSeparation.PolyMemory.Design.off_probe
#print axioms ProphetSeparation.PolyMemory.Design.query_realizes
#print axioms ProphetSeparation.PolyMemory.Design.row_base
#print axioms ProphetSeparation.PolyMemory.Design.proper_base
#print axioms ProphetSeparation.PolyMemory.Design.total_rate
#print axioms ProphetSeparation.PolyMemory.Design.load_bound
#print axioms ProphetSeparation.PolyMemory.Design.probe_out
#print axioms ProphetSeparation.PolyMemory.Design.all_zero
#print axioms ProphetSeparation.PolyMemory.Design.group_datum
#print axioms ProphetSeparation.PolyMemory.Design.marked_data
#print axioms ProphetSeparation.PolyMemory.Design.eligible_mem
#print axioms ProphetSeparation.PolyMemory.Design.band_count
#print axioms ProphetSeparation.PolyMemory.Design.query_switch
#print axioms ProphetSeparation.PolyMemory.Design.query_margin
#print axioms ProphetSeparation.PolyMemory.Design.num_le
#print axioms ProphetSeparation.PolyMemory.Design.size_bound
#print axioms ProphetSeparation.PolyMemory.Design.separated_query
#print axioms ProphetSeparation.PolyMemory.Design.advice_eq
#print axioms ProphetSeparation.PolyMemory.Design.price_in_row
#print axioms ProphetSeparation.PolyMemory.Design.finite_regret
#print axioms ProphetSeparation.PolyMemory.rank_only_lower
#print axioms ProphetSeparation.PolyMemory.rank_only_relative
#print axioms ProphetSeparation.PolyMemory.rank_only_lower_seeded
#print axioms ProphetSeparation.PolyMemory.rank_only_relative_seeded

/-! Competitive memory bounds and the running-reward game -/

#print axioms ProphetSeparation.WidthBarrier.memoryBound
#print axioms ProphetSeparation.WidthBarrier.StripBound
#print axioms ProphetSeparation.c_running
#print axioms ProphetSeparation.SignCert.Sign

#print axioms ProphetSeparation.WidthBarrier.refresh
#print axioms ProphetSeparation.WidthBarrier.distinct_dates
#print axioms ProphetSeparation.WidthBarrier.timedReward_liftPolicy
#print axioms ProphetSeparation.WidthBarrier.Controller.state_event
#print axioms ProphetSeparation.WidthBarrier.fixed_admissible
#print axioms ProphetSeparation.WidthBarrier.Controller.integrable_payoff
#print axioms ProphetSeparation.WidthBarrier.permute_dates
#print axioms ProphetSeparation.WidthBarrier.Controller.reward_eq_average
#print axioms ProphetSeparation.WidthBarrier.Controller.reward_le_of_fixed_dates
#print axioms ProphetSeparation.WidthBarrier.Controller.reward_eq_of_fixed_dates
#print axioms ProphetSeparation.WidthBarrier.Controller.reward_le_online
#print axioms ProphetSeparation.WidthBarrier.Controller.reward_nonneg
#print axioms ProphetSeparation.WidthBarrier.Controller.reward_le_prophet
#print axioms ProphetSeparation.WidthBarrier.Controller.reward_embed
#print axioms ProphetSeparation.WidthBarrier.seed_dominated
#print axioms ProphetSeparation.WidthBarrier.controller_ratios
#print axioms ProphetSeparation.WidthBarrier.memoryBound_le
#print axioms ProphetSeparation.WidthBarrier.coded_policy
#print axioms ProphetSeparation.WidthBarrier.flag_inclusion
#print axioms ProphetSeparation.WidthBarrier.bellman_counts
#print axioms ProphetSeparation.WidthBarrier.comparison_counts
#print axioms ProphetSeparation.WidthBarrier.counter_implementation
#print axioms ProphetSeparation.WidthBarrier.scheduled_counters
#print axioms ProphetSeparation.WidthBarrier.optimal_counters
#print axioms ProphetSeparation.WidthBarrier.optimal_flags
#print axioms ProphetSeparation.WidthBarrier.memoryBound_zero_one
#print axioms ProphetSeparation.Flags.D_le_memoryBound
#print axioms ProphetSeparation.WidthBarrier.memoryBound_le_c_adaptive
#print axioms ProphetSeparation.Flags.running_deficit
#print axioms ProphetSeparation.c_adaptive_le_c_running
#print axioms ProphetSeparation.Flags.adaptive_deficit
#print axioms ProphetSeparation.WidthBarrier.Controller.dateFree
#print axioms ProphetSeparation.WidthBarrier.one_bit
#print axioms ProphetSeparation.WidthBarrier.TwoPopulations.types
#print axioms ProphetSeparation.WidthBarrier.upper_budgets
#print axioms ProphetSeparation.WidthBarrier.bits_attained
#print axioms ProphetSeparation.WidthBarrier.flags_attained
#print axioms ProphetSeparation.WidthBarrier.budget_le
#print axioms ProphetSeparation.WidthBarrier.two_budget_le
#print axioms ProphetSeparation.WidthBarrier.width_one
#print axioms ProphetSeparation.WidthBarrier.predictor
#print axioms ProphetSeparation.WidthBarrier.predictor_randomized
#print axioms ProphetSeparation.WidthBarrier.pending_mem
#print axioms ProphetSeparation.WidthBarrier.count_mean
#print axioms ProphetSeparation.WidthBarrier.count_variance
#print axioms ProphetSeparation.WidthBarrier.pending_charge
#print axioms ProphetSeparation.WidthBarrier.unmatch
#print axioms ProphetSeparation.WidthBarrier.plant_measurable
#print axioms ProphetSeparation.WidthBarrier.plant_injective
#print axioms ProphetSeparation.WidthBarrier.paired_bound
#print axioms ProphetSeparation.WidthBarrier.sort_event
#print axioms ProphetSeparation.WidthBarrier.prior_event
#print axioms ProphetSeparation.WidthBarrier.disagreement_measurable
#print axioms ProphetSeparation.WidthBarrier.hidden_matching
#print axioms ProphetSeparation.WidthBarrier.hidden_matching_average
#print axioms ProphetSeparation.WidthBarrier.hybrid_path
#print axioms ProphetSeparation.WidthBarrier.revealed_le
#print axioms ProphetSeparation.WidthBarrier.change_revealed
#print axioms ProphetSeparation.WidthBarrier.following_integrable
#print axioms ProphetSeparation.WidthBarrier.payoff_integrable
#print axioms ProphetSeparation.WidthBarrier.performance_integrable
#print axioms ProphetSeparation.WidthBarrier.performance_identity
#print axioms ProphetSeparation.WidthBarrier.continuation_bounds
#print axioms ProphetSeparation.WidthBarrier.endpoints_nonpos
#print axioms ProphetSeparation.WidthBarrier.ordinary_performance
#print axioms ProphetSeparation.WidthBarrier.ordinary_mass
#print axioms ProphetSeparation.WidthBarrier.change_eq_disagreement
#print axioms ProphetSeparation.WidthBarrier.change_mul_eq_gain
#print axioms ProphetSeparation.WidthBarrier.near_estimate
#print axioms ProphetSeparation.WidthBarrier.far_estimate
#print axioms ProphetSeparation.WidthBarrier.strip_integral
#print axioms ProphetSeparation.WidthBarrier.seed_improvement
#print axioms ProphetSeparation.WidthBarrier.X_meas
#print axioms ProphetSeparation.WidthBarrier.Y_meas
#print axioms ProphetSeparation.WidthBarrier.threshold_measurable
#print axioms ProphetSeparation.WidthBarrier.exposure_measurable
#print axioms ProphetSeparation.WidthBarrier.survives_measurable
#print axioms ProphetSeparation.WidthBarrier.markTerm_measurable
#print axioms ProphetSeparation.WidthBarrier.depletionTerm_measurable
#print axioms ProphetSeparation.WidthBarrier.accept_integrable
#print axioms ProphetSeparation.WidthBarrier.exposure_integrable
#print axioms ProphetSeparation.WidthBarrier.exposure_bounds
#print axioms ProphetSeparation.WidthBarrier.survives_bounds
#print axioms ProphetSeparation.WidthBarrier.Slice.absolutelyContinuous
#print axioms ProphetSeparation.WidthBarrier.mark_bound
#print axioms ProphetSeparation.WidthBarrier.mark_integrable
#print axioms ProphetSeparation.WidthBarrier.depletion_bound
#print axioms ProphetSeparation.WidthBarrier.depletion_integrable
#print axioms ProphetSeparation.WidthBarrier.depletion_iterated
#print axioms ProphetSeparation.WidthBarrier.BaseGame.deficit_pos
#print axioms ProphetSeparation.WidthBarrier.SliceLimit.eventually_negative
#print axioms ProphetSeparation.WidthBarrier.hard_family
#print axioms ProphetSeparation.WidthBarrier.Obstruction.seeded
#print axioms ProphetSeparation.WidthBarrier.BaseGame.hard
#print axioms ProphetSeparation.WidthBarrier.fixed_obstruction
#print axioms ProphetSeparation.WidthBarrier.fixed_obstruction_adaptive
#print axioms ProphetSeparation.WidthBarrier.linear_obstruction
#print axioms ProphetSeparation.WidthBarrier.joint_obstruction
#print axioms ProphetSeparation.WidthBarrier.joint_obstruction_adaptive
#print axioms ProphetSeparation.WidthBarrier.memory_deficit
#print axioms ProphetSeparation.WidthBarrier.memory_deficit_adaptive
#print axioms ProphetSeparation.WidthBarrier.matching_rates_of_three_le
#print axioms ProphetSeparation.WidthBarrier.hard_of_strips
#print axioms ProphetSeparation.WidthBarrier.improvement_at
#print axioms ProphetSeparation.WidthBarrier.strip_improvement
#print axioms ProphetSeparation.WidthBarrier.subset_mean
#print axioms ProphetSeparation.WidthBarrier.centered_continuation
#print axioms ProphetSeparation.WidthBarrier.sample_dates
#print axioms ProphetSeparation.WidthBarrier.conditional_renew
#print axioms ProphetSeparation.WidthBarrier.suffix_renew
#print axioms ProphetSeparation.WidthBarrier.continuation_subset
#print axioms ProphetSeparation.WidthBarrier.average_future
#print axioms ProphetSeparation.WidthBarrier.renew_measurable
#print axioms ProphetSeparation.WidthBarrier.renew_preserving
#print axioms ProphetSeparation.WidthBarrier.renew_at_preserving
#print axioms ProphetSeparation.WidthBarrier.alive_error
#print axioms ProphetSeparation.WidthBarrier.depletionConstant_nonneg
#print axioms ProphetSeparation.WidthBarrier.reference_depletion
#print axioms ProphetSeparation.WidthBarrier.insertion
#print axioms ProphetSeparation.WidthBarrier.pendingSet_card
#print axioms ProphetSeparation.WidthBarrier.integrable_counts
#print axioms ProphetSeparation.WidthBarrier.count_moments
#print axioms ProphetSeparation.WidthBarrier.full_rate
#print axioms ProphetSeparation.WidthBarrier.full_rate_refined
#print axioms ProphetSeparation.WidthBarrier.aggregateConstant_pos
#print axioms ProphetSeparation.WidthBarrier.erased_rate
#print axioms ProphetSeparation.WidthBarrier.excess_rate
#print axioms ProphetSeparation.WidthBarrier.erased_excess
#print axioms ProphetSeparation.WidthBarrier.suffix_mean_bound
#print axioms ProphetSeparation.WidthBarrier.excess_refined
#print axioms ProphetSeparation.WidthBarrier.hazard_error
#print axioms ProphetSeparation.WidthBarrier.maximumLaw_integral
#print axioms ProphetSeparation.WidthBarrier.upgrade_integral
#print axioms ProphetSeparation.WidthBarrier.scaled_maximum
#print axioms ProphetSeparation.WidthBarrier.damp_integrable
#print axioms ProphetSeparation.WidthBarrier.damp_error
#print axioms ProphetSeparation.WidthBarrier.slice_expansion
#print axioms ProphetSeparation.WidthBarrier.rate_error
#print axioms ProphetSeparation.WidthBarrier.triangular
#print axioms ProphetSeparation.WidthBarrier.income_integrable
#print axioms ProphetSeparation.WidthBarrier.alive_ac
#print axioms ProphetSeparation.WidthBarrier.alive_mem
#print axioms ProphetSeparation.WidthBarrier.fixedReward_integrable
#print axioms ProphetSeparation.WidthBarrier.alive_pre
#print axioms ProphetSeparation.WidthBarrier.income_pre
#print axioms ProphetSeparation.WidthBarrier.excess_pre
#print axioms ProphetSeparation.WidthBarrier.post_reward
#print axioms ProphetSeparation.WidthBarrier.fixedReward_split
#print axioms ProphetSeparation.WidthBarrier.boundary_integral
#print axioms ProphetSeparation.WidthBarrier.afterError_integrable
#print axioms ProphetSeparation.WidthBarrier.pending_reward
#print axioms ProphetSeparation.WidthBarrier.excess_integrable
#print axioms ProphetSeparation.WidthBarrier.beforeError_integrable
#print axioms ProphetSeparation.WidthBarrier.suffixMean_error
#print axioms ProphetSeparation.WidthBarrier.correction_integrable
#print axioms ProphetSeparation.WidthBarrier.correction_integral
#print axioms ProphetSeparation.WidthBarrier.reference_correction
#print axioms ProphetSeparation.WidthBarrier.quiet_bounds
#print axioms ProphetSeparation.WidthBarrier.quiet_ac
#print axioms ProphetSeparation.WidthBarrier.survival_ac
#print axioms ProphetSeparation.WidthBarrier.survival_initial
#print axioms ProphetSeparation.WidthBarrier.hazard_mul
#print axioms ProphetSeparation.WidthBarrier.survival_deriv
#print axioms ProphetSeparation.WidthBarrier.hazard_deriv
#print axioms ProphetSeparation.WidthBarrier.firstDensity_integrable
#print axioms ProphetSeparation.WidthBarrier.survival_hazard_integrable
#print axioms ProphetSeparation.WidthBarrier.survival_exp
#print axioms ProphetSeparation.WidthBarrier.after_sure
#print axioms ProphetSeparation.WidthBarrier.before_sure
#print axioms ProphetSeparation.WidthBarrier.unrounded_cdf
#print axioms ProphetSeparation.WidthBarrier.unrounded_prophet
#print axioms ProphetSeparation.WidthBarrier.upgrade_bounds
#print axioms ProphetSeparation.WidthBarrier.prize_probability
#print axioms ProphetSeparation.WidthBarrier.unrounded_prophet_error
#print axioms ProphetSeparation.WidthBarrier.grid_measurable
#print axioms ProphetSeparation.WidthBarrier.grid_fixes
#print axioms ProphetSeparation.WidthBarrier.grid_zero
#print axioms ProphetSeparation.WidthBarrier.grid_error
#print axioms ProphetSeparation.WidthBarrier.grid_finite
#print axioms ProphetSeparation.WidthBarrier.map_draws
#print axioms ProphetSeparation.WidthBarrier.map_populations
#print axioms ProphetSeparation.WidthBarrier.map_prophet
#print axioms ProphetSeparation.WidthBarrier.mapRecord_measurable
#print axioms ProphetSeparation.WidthBarrier.Controller.simulate_reward
#print axioms ProphetSeparation.WidthBarrier.rounded_instance
#print axioms ProphetSeparation.WidthBarrier.prizeChance_mem
#print axioms ProphetSeparation.WidthBarrier.upgrade_prob
#print axioms ProphetSeparation.WidthBarrier.upgrade_ae
#print axioms ProphetSeparation.WidthBarrier.upgrade_ordinary
#print axioms ProphetSeparation.WidthBarrier.intensity_split
#print axioms ProphetSeparation.WidthBarrier.intensity_ac
#print axioms ProphetSeparation.WidthBarrier.intensity_positive
#print axioms ProphetSeparation.WidthBarrier.offerLaw_prob
#print axioms ProphetSeparation.WidthBarrier.cap_nonneg
#print axioms ProphetSeparation.WidthBarrier.offerLaw_support
#print axioms ProphetSeparation.WidthBarrier.offerLaw_range
#print axioms ProphetSeparation.WidthBarrier.offerLaw_finite
#print axioms ProphetSeparation.WidthBarrier.Pools.special_ne
#print axioms ProphetSeparation.WidthBarrier.Pools.background_ne
#print axioms ProphetSeparation.WidthBarrier.unrounded_populations
#print axioms ProphetSeparation.WidthBarrier.ordinary_intensity
#print axioms ProphetSeparation.WidthBarrier.total_intensity_on
#print axioms ProphetSeparation.WidthBarrier.total_intensity
#print axioms ProphetSeparation.WidthBarrier.curve_slope
#print axioms ProphetSeparation.WidthBarrier.curve_measurable
#print axioms ProphetSeparation.WidthBarrier.reference_borel
#print axioms ProphetSeparation.WidthBarrier.reference_zero
#print axioms ProphetSeparation.WidthBarrier.reference_prize
#print axioms ProphetSeparation.WidthBarrier.reference_ordinary
#print axioms ProphetSeparation.WidthBarrier.construction_strips
#print axioms ProphetSeparation.WidthBarrier.pools_exist
#print axioms ProphetSeparation.WidthBarrier.maxDensity_integrable
#print axioms ProphetSeparation.WidthBarrier.atomless_of_positive
#print axioms ProphetSeparation.WidthBarrier.singleton_null
#print axioms ProphetSeparation.WidthBarrier.maximumLaw_prob
#print axioms ProphetSeparation.WidthBarrier.maximumLaw_cdf
#print axioms ProphetSeparation.WidthBarrier.maximumLaw_positive_mass
#print axioms ProphetSeparation.WidthBarrier.maximumLaw_ae
#print axioms ProphetSeparation.WidthBarrier.observeAt_preserving
#print axioms ProphetSeparation.WidthBarrier.observeAt_ae
#print axioms ProphetSeparation.WidthBarrier.observeAt_integrable
#print axioms ProphetSeparation.WidthBarrier.markAverage_integrable
#print axioms ProphetSeparation.WidthBarrier.integrate_observation
#print axioms ProphetSeparation.WidthBarrier.byStatus_integral
#print axioms ProphetSeparation.WidthBarrier.observation_strips
#print axioms ProphetSeparation.WidthBarrier.ordinary_strips
#print axioms ProphetSeparation.WidthBarrier.observeAt_measurable
#print axioms ProphetSeparation.WidthBarrier.statusTest_mem
#print axioms ProphetSeparation.WidthBarrier.statusTest_measurable
#print axioms ProphetSeparation.WidthBarrier.byStatus_gain
#print axioms ProphetSeparation.WidthBarrier.status_matching
#print axioms ProphetSeparation.WidthBarrier.predictor_small
#print axioms ProphetSeparation.WidthBarrier.Schedule.program
#print axioms ProphetSeparation.WidthBarrier.Schedule.imbalance_zero
#print axioms ProphetSeparation.WidthBarrier.Schedule.imbalance_le
#print axioms ProphetSeparation.WidthBarrier.Schedule.imbalance_small
#print axioms ProphetSeparation.WidthBarrier.flagBudget_le
#print axioms ProphetSeparation.WidthBarrier.counterBudget_le
#print axioms ProphetSeparation.WidthBarrier.upper_rates
#print axioms ProphetSeparation.WidthBarrier.ignore_free
#print axioms ProphetSeparation.WidthBarrier.Obstruction.bound
#print axioms ProphetSeparation.WidthBarrier.HardParameters.all_sizes
#print axioms ProphetSeparation.WidthBarrier.HardParameters.joint_gap
#print axioms ProphetSeparation.WidthBarrier.HardParameters.joint_gap_adaptive
#print axioms ProphetSeparation.WidthBarrier.HardParameters.consequences
#print axioms ProphetSeparation.WidthBarrier.HardParameters.consequences_adaptive
#print axioms ProphetSeparation.WidthBarrier.HardParameters.fraction_pos
#print axioms ProphetSeparation.WidthBarrier.HardParameters.fixed_size
#print axioms ProphetSeparation.WidthBarrier.HardParameters.floor_regime
#print axioms ProphetSeparation.WidthBarrier.HardParameters.fixed_shortfall
#print axioms ProphetSeparation.WidthBarrier.HardParameters.linear_gap
#print axioms ProphetSeparation.WidthBarrier.HardParameters.linear_gap_adaptive
#print axioms ProphetSeparation.WidthBarrier.HardParameters.lower_budgets
#print axioms ProphetSeparation.WidthBarrier.budget_rates
#print axioms ProphetSeparation.WidthBarrier.HardParameters.matching_rates
#print axioms ProphetSeparation.WidthBarrier.HardParameters.two_rates
#print axioms ProphetSeparation.WidthBarrier.HardParameters.law_rates

/-! The running-reward benchmark and its connection to finite instances -/

#print axioms ProphetSeparation.RunningGame.firstMoment_nonneg
#print axioms ProphetSeparation.RunningGame.response_integrable
#print axioms ProphetSeparation.RunningGame.response_mono
#print axioms ProphetSeparation.RunningGame.response_bounds
#print axioms ProphetSeparation.RunningGame.response_continuous
#print axioms ProphetSeparation.RunningGame.factor
#print axioms ProphetSeparation.RunningGame.firstEvent_continuous
#print axioms ProphetSeparation.RunningGame.alone_continuous
#print axioms ProphetSeparation.RunningGame.pending_continuous
#print axioms ProphetSeparation.RunningGame.firstEvent_linear
#print axioms ProphetSeparation.RunningGame.firstEvent_le_linear
#print axioms ProphetSeparation.RunningGame.rate_nonneg
#print axioms ProphetSeparation.RunningGame.truncation_bounds
#print axioms ProphetSeparation.RunningGame.alone_bdd
#print axioms ProphetSeparation.RunningGame.pending_bdd
#print axioms ProphetSeparation.RunningGame.X_bounds
#print axioms ProphetSeparation.RunningGame.weighted_bounds
#print axioms ProphetSeparation.RunningGame.Y_bounds
#print axioms ProphetSeparation.RunningGame.benchmark_integrable
#print axioms ProphetSeparation.runningRatios_nonempty
#print axioms ProphetSeparation.runningRatios_nonneg
#print axioms ProphetSeparation.c_running_isGLB
#print axioms ProphetSeparation.c_running_nonneg
#print axioms ProphetSeparation.c_running_le
#print axioms ProphetSeparation.RunningGame.alone_limit
#print axioms ProphetSeparation.RunningGame.pending_limit
#print axioms ProphetSeparation.RunningGame.alone_equation
#print axioms ProphetSeparation.RunningGame.pending_equation
#print axioms ProphetSeparation.RunningGame.X_deriv
#print axioms ProphetSeparation.RunningGame.weighted_deriv
#print axioms ProphetSeparation.RunningGame.X_mono
#print axioms ProphetSeparation.RunningGame.X_zero
#print axioms ProphetSeparation.RunningGame.weighted_zero
#print axioms ProphetSeparation.RunningGame.Y_continuous
#print axioms ProphetSeparation.RunningGame.weighted_eq
#print axioms ProphetSeparation.RunningGame.scale_response
#print axioms ProphetSeparation.RunningGame.Y_mono
#print axioms ProphetSeparation.RunningGame.growth_eq
#print axioms ProphetSeparation.RunningGame.growth_continuous
#print axioms ProphetSeparation.RunningGame.pendingGrowth_continuous
#print axioms ProphetSeparation.RunningGame.weighted_growth
#print axioms ProphetSeparation.RunningGame.X_integral
#print axioms ProphetSeparation.RunningGame.weighted_integral
#print axioms ProphetSeparation.RunningGame.X_reverse_ac
#print axioms ProphetSeparation.RunningGame.weighted_reverse_ac
#print axioms ProphetSeparation.RunningGame.post_product_ac
#print axioms ProphetSeparation.RunningGame.pre_product_ac
#print axioms ProphetSeparation.RunningGame.post_balance
#print axioms ProphetSeparation.RunningGame.pre_balance
#print axioms ProphetSeparation.WidthBarrier.pending_weight
#print axioms ProphetSeparation.WidthBarrier.survival_weight
#print axioms ProphetSeparation.WidthBarrier.weighted_error
#print axioms ProphetSeparation.WidthBarrier.Test.rate_integrable
#print axioms ProphetSeparation.WidthBarrier.Test.payment_integrable
#print axioms ProphetSeparation.WidthBarrier.Test.rate_nonneg
#print axioms ProphetSeparation.WidthBarrier.Test.miss_bounds
#print axioms ProphetSeparation.WidthBarrier.Test.noHit_bounds
#print axioms ProphetSeparation.WidthBarrier.Test.noHit_measurable
#print axioms ProphetSeparation.WidthBarrier.Test.noHit_integrable
#print axioms ProphetSeparation.WidthBarrier.Test.miss_integral
#print axioms ProphetSeparation.WidthBarrier.Test.survival_eq
#print axioms ProphetSeparation.WidthBarrier.Test.paymentAt_integrable
#print axioms ProphetSeparation.WidthBarrier.Test.paymentAt_integral
#print axioms ProphetSeparation.WidthBarrier.Test.firstPayment_integral
#print axioms ProphetSeparation.WidthBarrier.Test.terminal_miss
#print axioms ProphetSeparation.WidthBarrier.Test.terminal_hit
#print axioms ProphetSeparation.WidthBarrier.Test.terminal_integral
#print axioms ProphetSeparation.WidthBarrier.payoff_suffix
#print axioms ProphetSeparation.WidthBarrier.following_suffix
#print axioms ProphetSeparation.WidthBarrier.suffix_congr
#print axioms ProphetSeparation.WidthBarrier.reference_average
#print axioms ProphetSeparation.WidthBarrier.suffix_measurable
#print axioms ProphetSeparation.WidthBarrier.suffix_bound
#print axioms ProphetSeparation.WidthBarrier.futurePay_integrable
#print axioms ProphetSeparation.WidthBarrier.massBound_one
#print axioms ProphetSeparation.WidthBarrier.testBound_one
#print axioms ProphetSeparation.WidthBarrier.threshold_bounds
#print axioms ProphetSeparation.WidthBarrier.Large.pos
#print axioms ProphetSeparation.WidthBarrier.Large.bg_pos
#print axioms ProphetSeparation.WidthBarrier.fixedTest_ordinary
#print axioms ProphetSeparation.WidthBarrier.residual_ac
#print axioms ProphetSeparation.WidthBarrier.residual_mass
#print axioms ProphetSeparation.WidthBarrier.Probe.integral_on
#print axioms ProphetSeparation.WidthBarrier.Probe.integral_maximum
#print axioms ProphetSeparation.WidthBarrier.Probe.special_eq
#print axioms ProphetSeparation.WidthBarrier.Probe.background_eq
#print axioms ProphetSeparation.WidthBarrier.unrounded_positiveQuiet
#print axioms ProphetSeparation.WidthBarrier.unrounded_correction
#print axioms ProphetSeparation.WidthBarrier.Large.quiet
#print axioms ProphetSeparation.WidthBarrier.special_quiet
#print axioms ProphetSeparation.WidthBarrier.background_quiet
#print axioms ProphetSeparation.WidthBarrier.labelConstant_nonneg
#print axioms ProphetSeparation.WidthBarrier.special_scale
#print axioms ProphetSeparation.WidthBarrier.special_unit
#print axioms ProphetSeparation.WidthBarrier.special_error
#print axioms ProphetSeparation.WidthBarrier.background_error
#print axioms ProphetSeparation.WidthBarrier.arrival_ae
#print axioms ProphetSeparation.WidthBarrier.surplus_ae
#print axioms ProphetSeparation.WidthBarrier.quiet_approx
#print axioms ProphetSeparation.WidthBarrier.special_surplus
#print axioms ProphetSeparation.WidthBarrier.SliceLimit.toBaseGame

/-! Existence of the negative slice and its memory consequences -/

#print axioms ProphetSeparation.WidthBarrier.running_competitor
#print axioms ProphetSeparation.WidthBarrier.capped_optimum
#print axioms ProphetSeparation.WidthBarrier.stream_clock
#print axioms ProphetSeparation.WidthBarrier.stream_bound
#print axioms ProphetSeparation.WidthBarrier.lowerSlopes
#print axioms ProphetSeparation.WidthBarrier.Variation.Move.online_lim
#print axioms ProphetSeparation.WidthBarrier.Variation.response_eq_score
#print axioms ProphetSeparation.WidthBarrier.Variation.response_price
#print axioms ProphetSeparation.WidthBarrier.optimum_exists
#print axioms ProphetSeparation.WidthBarrier.bottom_geometry
#print axioms ProphetSeparation.WidthBarrier.Optimum.crossings
#print axioms ProphetSeparation.WidthBarrier.Variation.stationary
#print axioms ProphetSeparation.WidthBarrier.RowGeometry.rows
#print axioms ProphetSeparation.WidthBarrier.shrinking_slices
#print axioms ProphetSeparation.WidthBarrier.sliceLimit_nonempty
#print axioms ProphetSeparation.WidthBarrier.baseGame_nonempty
#print axioms ProphetSeparation.WidthBarrier.hard_family_running
#print axioms ProphetSeparation.WidthBarrier.memory_deficit_running
#print axioms ProphetSeparation.WidthBarrier.joint_obstruction_running
#print axioms ProphetSeparation.WidthBarrier.memory_deficit_of_comparison
#print axioms ProphetSeparation.WidthBarrier.joint_obstruction_of_comparison
#print axioms ProphetSeparation.WidthBarrier.matching_rates_of_comparison

/-! # Statement checks

Check the resource bounds and benchmarks independently of the axiom reports.
-/

section
open ProphetSeparation WidthBarrier

example {n : ℕ} (I : Instance n) {ε : ℝ} (he : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : Controller n 0 (2 ^ Online.polyBits ε), C.dateFree ∧
      (1-ε) * General.online (General.embed I) ≤ C.reward (General.embed I) none :=
  Online.poly_upper I he

example {ε : ℝ} (he : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (Online.polyBits ε : ℝ) ≤ 10^44 * (1/ε)^2 * (1 + Real.log (1/ε))^7 :=
  Online.polyBits_le he

example {n : ℕ} (I : Instance n) {ε : ℝ} (he : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : Controller n 0 (2 ^ Online.Direct.directBits ε), C.dateFree ∧
      (1-ε) * General.online (General.embed I) ≤ C.reward (General.embed I) none :=
  Online.Direct.exists_controller_ge_of_directBits I he

example {ε : ℝ} (he : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (Online.Direct.directBits ε : ℝ) ≤ 10^30 * (1/ε) * (1 + Real.log (1/ε))^6 :=
  Online.Direct.directBits_le he

example {n r : ℕ} (I : Instance n) (hr : LawTypes r (General.embed I))
    {ε : ℝ} (he : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ C : Controller n (Online.flagLimit r ε) 1, C.dateFree ∧ C.flagsOnly ∧
      (1-ε) * General.online (General.embed I) ≤ C.reward (General.embed I) none) ∧
    (∃ C : Controller n 0 (2 ^ Online.bitLimit n r ε), C.dateFree ∧
      (1-ε) * General.online (General.embed I) ≤ C.reward (General.embed I) none) :=
  Online.exists_controller_ge_of_lawTypes I hr he

open MeasureTheory Real in
example {n m N k S : ℕ} (hm : 2 ≤ m) (he : Even m) (hN : 901*m ≤ N)
    (R Z : Finset (Fin n)) (hR : R.card = m) (hZ : Z.card = N) (hd : Disjoint R Z)
    (j : Fin n) (hj : j ∉ R ∪ Z) (v : Draw n) (C : Controller n k S)
    (hk : 900*k ≤ m) (hs : log ((S:ℝ)+1) ≤ (Nat.log 2 m:ℝ)/7200) :
    (1:ℝ)/1000 ≤ ∫ x, max (pendingCount (x j) R x - (m:ℝ)/2) 0 -
      disagreement C none j true x v * (pendingCount (x j) R x - (m:ℝ)/2) ∂dates n :=
  Online.sure_strip hm he hN R Z hR hZ hd j hj v C hk hs

open Real in
example {m N : ℕ} (hm : 2 ≤ m) (he : Even m) (hN : 901*m ≤ N) :
    ∃ I : Instance (m+N+1), let J := General.embed I
    LawTypes 2 J ∧ ¬ LawTypes 1 J ∧
    (∀ i, 0 < J.law i {0} ∧ J.law i {0} < 1) ∧
    0 < General.online J ∧ General.online J ≤ 1 ∧
    ∀ k S : ℕ, 900*k ≤ m → log ((S:ℝ)+1) ≤ (Nat.log 2 m:ℝ)/7200 →
    ∀ C : Controller (m+N+1) k S,
      C.reward J none + (1/(32000*(m:ℝ)))^2 ≤ General.online J :=
  Online.two_law_regret hm he hN

example (n : ℕ) : Online.sufficientDateFree n 1 0 0 := Online.one_law_bits n

open Real in
example {r : ℕ} (hr : 2 ≤ r) :
    ∃ a b T₀ : ℝ, 0 < a ∧ 0 < b ∧ 3 ≤ T₀ ∧ ∀ n : ℕ, ∀ ε : ℝ, 0 ≤ ε →
      T₀ ≤ budgetScale n ε →
      (∀ d : ℕ, Online.sufficient n r ε d → a * logb 2 (budgetScale n ε) ≤ d) ∧
      ∃ d : ℕ, (d:ℝ) ≤ b * logb 2 (budgetScale n ε) ∧ Online.sufficientDateFree n r ε d :=
  Online.fixed_law_bits hr

open EPTAS in
example (x : ListedInput) (h : x.Valid) :
    let r := EPTAS.compile x
    let I := General.embed (x.I h)
    let opt := General.online I
    r.out.Valid x.n ∧ (r.out.K x.n).card ≤ EPTAS.flagLimit x.k ∧ General.Admissible (r.out.policy x.n) ∧
      (1-x.eps)*opt ≤ r.out.lo.real ∧ r.out.lo.real ≤ General.reward I (r.out.policy x.n) ∧
      opt ≤ r.out.hi.real ∧ r.out.hi.real - r.out.lo.real ≤ x.eps*opt ∧
      r.bill.charge + r.out.bits ≤ EPTAS.parameterCost x.k * (x.bits+1)^EPTAS.degree :=
  EPTAS.computed_eptas x h

example : memoryBound 0 1 = c_first := memoryBound_zero_one
example (k : ℕ) : Flags.D k ≤ memoryBound k 1 := Flags.D_le_memoryBound k
example (k S : ℕ) (hS : 0 < S) : memoryBound k S ≤ c_adaptive :=
  memoryBound_le_c_adaptive k S hS
example : ∃ a : ℝ, 0 < a ∧ ∀ k : ℕ, a / (1 + k) ≤ c_running - Flags.D k :=
  Flags.running_deficit
example : c_adaptive ≤ c_running := c_adaptive_le_c_running

-- The unconditional comparison cannot be used as a proof of the strict reverse.
example : ¬ c_running < c_adaptive := by
  fail_if_success have : c_running < c_adaptive := c_adaptive_le_c_running
  exact not_lt_of_ge c_adaptive_le_c_running

example (Hcmp : c_running ≤ c_adaptive) :
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℕ, 1 ≤ k →
      a / (1 + k) ≤ c_adaptive - Flags.D k ∧ c_adaptive - Flags.D k ≤ c_adaptive / (4*k + 1) :=
  Flags.adaptive_deficit Hcmp

example : Flags.D 0 = c_first := Flags.D_zero
example {k : ℕ} (hk : 1 ≤ k) :
    c_adaptive / (1 + 1 / (4*(k:ℝ))) ≤ Flags.D k := Flags.c_adaptive_div_le_D hk
example {k m : ℕ} (hm : 1 ≤ m) (hk : m < k) :
    c_adaptive / (1 + (1 + 1/(m:ℝ)) / (8*((k:ℝ)-m))) ≤ Flags.D k :=
  Flags.c_adaptive_div_le_D_refined hm hk

example : reward OneFlag.phiGame OneFlag.flag = online OneFlag.phiGame :=
  OneFlag.flag_optimal
example : sSup OneFlag.payments / online OneFlag.phiGame < 889471 / 1000000 :=
  OneFlag.sup_ratio

open Online.Six in
example : General.online (General.embed game) = 231/256 := online_eq
open Online.Six in
example (C : Controller 6 0 2) : C.reward (General.embed game) none ≤ 3461/3840 :=
  bit_upper C
open Online.Six in
example : ∃ C : Controller 6 0 2, C.dateFree ∧ C.reward (General.embed game) none = 3461/3840 :=
  bit_attains
open Online.Six in
example : ∃ C : Controller 6 0 3, C.dateFree ∧ C.reward (General.embed game) none = 231/256 :=
  three_attains

open Real in
example (β : ℝ) (hβ : 6 < β) :
    ∃ b c D : ℝ, 0 < b ∧ 0 < c ∧ 0 < D ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    ∃ k : ℕ, (k:ℝ) ≤ D * log m ∧ ∀ L : ℕ, 0 < L → ∀ z : ℕ,
    let n := 2*m*L+k+1+z
    ∃ I : Instance n, (Set.range I).ncard ≤ m+k+2 ∧
    (∀ i, ∀ v ∈ (I i).support, v ≤ 1 ∧ (∃ q : ℚ, v = q) ∧ ∃ q : ℚ, (I i).mass v = q) ∧
    0 < General.online (General.embed I) ∧
    ∀ S : ℕ, (S : ℝ) ≤ 2 ^ (b * m * logb 2 ((L:ℝ)+1)) → ∀ C : Controller n 0 S,
      C.reward (General.embed I) none ≤
        (1 - c * (m:ℝ)^(-β) / (L:ℝ)^2) * General.online (General.embed I) :=
  PolyMemory.rank_only_relative β hβ

example {n d : ℕ} (I : General.Instance n) (hn : 0 < n) (hI : LawTypes d I)
    (hp : 0 < General.prophet I) {ε : ℝ} (he : 0 ≤ ε) :
    (∃ C : Controller n (flagBudget n ε) 1, C.dateFree ∧ C.flagsOnly ∧
      (c_adaptive - ε) * General.prophet I ≤ C.reward I none) ∧
    (∃ C : Controller n 0 (2 ^ (d * Nat.clog 2 (flagBudget n ε + 1))), C.dateFree ∧
      (c_adaptive - ε) * General.prophet I ≤ C.reward I none) :=
  upper_budgets I hn hI hp he

example : SignCert.Sign := SignCert.sign
example (G : BaseGame) : ∃ p : HardParameters, p.HardFamily c_running := hard_family G
example (G : BaseGame) :
    ∃ c₂ r : ℝ, 0 < c₂ ∧ 0 < r ∧ ∀ k S : ℕ, 0 < S →
      memoryBound k S ≤ c_running - c₂ / (1 + k + (S:ℝ)^r) :=
  joint_obstruction G
example (G : BaseGame) (Hcmp : c_running ≤ c_adaptive) :
    ∃ c₂ r : ℝ, 0 < c₂ ∧ 0 < r ∧ ∀ k S : ℕ, 0 < S →
      memoryBound k S ≤ c_adaptive - c₂ / (1 + k + (S:ℝ)^r) :=
  joint_obstruction_adaptive G Hcmp
example (G : BaseGame) (Hcmp : c_running ≤ c_adaptive) :
    MatchingRates (fun _ ↦ TwoPopulations) ∧
      ∀ d : ℕ, 3 ≤ d → MatchingRates (fun _ ↦ LawTypes d) :=
  matching_rates_of_three_le G Hcmp

example : Nonempty SliceLimit := sliceLimit_nonempty
example : Nonempty BaseGame := baseGame_nonempty

-- Removing G must leave the complete type unchanged, including any comparison.
run_cmd
  for (source, target) in [
      (``hard_family, ``hard_family_running),
      (``memory_deficit, ``memory_deficit_running),
      (``joint_obstruction, ``joint_obstruction_running),
      (``memory_deficit_adaptive, ``memory_deficit_of_comparison),
      (``joint_obstruction_adaptive, ``joint_obstruction_of_comparison),
      (``matching_rates_of_three_le, ``matching_rates_of_comparison)] do
    let .forallE _ dom body _ := (← Lean.getConstInfo source).type
      | throwError "{source} is missing the base game argument"
    unless dom.isConstOf ``BaseGame && !body.hasLooseBVars &&
        body == (← Lean.getConstInfo target).type do
      throwError "{target} must remove exactly the base game argument of {source}"
end

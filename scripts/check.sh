#!/usr/bin/env bash
# Run bash scripts/check.sh to build both papers' Lean results, check their
# axiom reports and examples, build the nested running comparison package
# without any upstream proof package, and audit each verification table separately.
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
guides = [Path("paper") / key / "README.md" for key in ("adaptivity", "memory")]
adaptivity_guide, memory_guide = (path.read_text() for path in guides)
for filename in ("README.md", "CITATION.cff", *guides):
    if re.search(r"[⟦⟧]|\b(?:TODO|TBD)\b", Path(filename).read_text()):
        sys.exit(f"Unresolved placeholder in {filename}")
checks = [
    ("theorem c_first_ge_720 : (720 : ℝ) / 1000 ≤ c_first :=" in calibration,
     "first-eligible lower bound"),
    ("theorem c_adaptive_ge_720 : (720 : ℝ) / 1000 ≤ c_adaptive :=" in calibration, "general lower bound"),
    ("0.720 ≤ `c_first` < 0.722260" in adaptivity_guide, "Adaptivity guide first-eligible guarantee"),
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
    ("`c_first` + 10⁻¹¹ ≤ C" in adaptivity_guide, "Adaptivity guide margin"),
    ("| Uniform separation | c_first + 10⁻¹¹ ≤ C | "
     "[`c_first_add_mul_prophet_le_online`, `General.c_first_add_mul_prophet_le_online`, "
     "`c_first_add_le_c_finite`, `c_first_add_le_c_adaptive`]"
     "(../../ProphetSeparation/WindowStrong/Result.lean)" in adaptivity_guide, "Adaptivity guide uniform separation"),
    (readme.startswith("# Prophet secretary, adaptivity and memory\n"),
     "README headline"),
    ('rev = "v2.1.0"' in readme, "README dependency"),
    (all(f"]({p})" in readme for p in guides), "README paper guides"),
    ("`c_first_add_le_c_adaptive`" in readme, "README separation theorem"),
    (all(f"`{name}`" in readme and f"`{name}`" in memory_guide for name in (
        "Online.Direct.exists_controller_ge_of_directBits", "PolyMemory.rank_only_relative",
        "Online.fixed_law_bits", "EPTAS.computed_eptas")), "README memory results"),
    (all(t in text for t in ("(FA)", "RunningComparison.UpstreamFiniteApproximation",
                             "c_running_eq_c_adaptive_of") for text in (readme, memory_guide)),
     "Comparison with the adaptive benchmark under (FA)"),
    (all("WidthBarrier.memory_deficit_running" in text for text in (readme, memory_guide)),
     "Memory lower bound for the running benchmark"),
    ("WidthBarrier.baseGame_nonempty" in memory_guide, "Base game existence"),
]
for page in (Path("README.md"), *guides):
    for href in re.findall(r"\]\(([^)\s]+)\)", page.read_text()):
        path = href.partition("#")[0]
        if path and not path.startswith(("https://", "http://")) and not (page.parent / path).exists():
            sys.exit(f"{page}: broken local link {href}")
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
if not all(x in examples[0] for x in ("Online.fixed_law_bits", "#check EPTAS.computed_eptas")):
    sys.exit("The README example must use the fixed-law bound and check the compiler theorem")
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

# The running comparison (Theorem 12 of the memory paper) is the nested package in comparison/.
# It takes the finite approximation input (FA) as a hypothesis. No upstream proof package
# may enter it: not as a Lake requirement, not in a manifest and not on the load path.
python3 -IB - <<'PY'
from pathlib import Path
import json
import os
import re
import sys
import tomllib

upstream = re.compile(r"prophet[-_]?inequalities|NavneelSinghal|ProphetSecretary", re.I)
configs = set()
for top, dirs, files in os.walk("."):
    dirs[:] = [d for d in dirs if d not in (".lake", ".git")]
    configs |= {Path(top, f) for f in files if f in ("lakefile.toml", "lakefile.lean", "lake-manifest.json")}
expected = {Path(d, f) for d in (".", "comparison") for f in ("lakefile.toml", "lake-manifest.json")}
if configs != expected:
    sys.exit(f"Unexpected Lake configuration files: {sorted(map(str, configs ^ expected))}")
for path in sorted(configs):
    if upstream.search(path.read_text()):
        sys.exit(f"{path} names an upstream proof package")
requires = tomllib.loads(Path("comparison/lakefile.toml").read_text()).get("require", [])
if requires != [{"name": "prophet_separation", "path": ".."}]:
    sys.exit(f"comparison/lakefile.toml must require only the parent package by path, not {requires}")


def packages(path):
    entries = json.loads(Path(path).read_text())["packages"]
    names = [p["name"] for p in entries]
    if len(names) != len(set(names)):
        sys.exit(f"{path} lists a package twice: {sorted({n for n in names if names.count(n) > 1})}")
    return {p["name"]: {k: v for k, v in p.items() if k != "inherited"} for p in entries}


root, nested = packages("lake-manifest.json"), packages("comparison/lake-manifest.json")
parent = nested.pop("prophet_separation", None)
if not parent or parent["type"] != "path" or parent["dir"] != "..":
    sys.exit("comparison/lake-manifest.json must pin the parent package by relative path")
if nested != root:
    sys.exit("comparison/lake-manifest.json must pin exactly the parent's dependencies")
print(f"No upstream package in {len(configs)} Lake files; comparison pins the parent and {len(root)} shared packages.")
PY
mkdir -p comparison/.lake
[ -e comparison/.lake/packages ] || ln -s ../../.lake/packages comparison/.lake/packages
(cd comparison && lake build --wfail)
# The load path may hold only this repository's builds, the pinned packages and the toolchain.
for dir in . comparison; do
  # The heredoc is Python's standard input, so the environment arrives as arguments.
  sysroot=$(cd "$dir" && lake env printenv LEAN_SYSROOT)
  path=$(cd "$dir" && lake env printenv LEAN_PATH)
  python3 -IB - "$dir" "$sysroot" "$path" <<'PY'
from pathlib import Path
import json
import os
import sys

here, sysroot, path = sys.argv[1:]
if not sysroot or not path:
    sys.exit(f"{here}: Lake reported an empty LEAN_SYSROOT or LEAN_PATH")
toolchain = Path("lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
if Path(sysroot).resolve().name != toolchain:
    sys.exit(f"{here}: toolchain {sysroot} differs from lean-toolchain")
pinned = [p["name"] for p in json.loads(Path("lake-manifest.json").read_text())["packages"]]
lib = Path(".lake/build/lib/lean")
roots = [Path(sysroot) / "lib/lean", lib, *(Path(".lake/packages", name) / lib for name in pinned)]
if here != ".":
    roots.append(Path(here) / lib)
expected = {os.path.realpath(r) for r in roots}
entries = [os.path.realpath(Path(here, e)) for e in path.split(":") if e]
if len(entries) != len(set(entries)):
    sys.exit(f"{here}: LEAN_PATH repeats an entry")
if set(entries) != expected:
    sys.exit(f"{here}: LEAN_PATH differs from the intended roots: missing "
             f"{sorted(expected - set(entries))}, extra {sorted(set(entries) - expected)}")
stores = {s.name for s in (Path(here) / ".lake/packages").iterdir() if s.is_dir()}
if not stores <= set(pinned):
    sys.exit(f"{here}: unpinned packages {sorted(stores - set(pinned))}")
print(f"{here}: LEAN_PATH is exactly the toolchain, this repository and {len(pinned)} pinned packages.")
PY
done
comparison=$(mktemp)
guide=$(mktemp --suffix=.lean)
trap 'rm -f -- "$log" "$readme" "$comparison" "$guide"' EXIT
(cd comparison && lake env lean -DautoImplicit=false -DwarningAsError=true Verify.lean) | tee "$comparison"
python3 -IB - "$comparison" "$guide" <<'PY'
from pathlib import Path
import os
import re
import sys

sys.path.insert(0, "scripts")
from check_papers import check_qualified_reports, qualified

check_qualified_reports(Path(sys.argv[1]).read_text(),
                        qualified(Path("comparison/Verify.lean"), ("RunningComparison", "ProphetSeparation")))
bad = re.compile(r"\b(sorry|admit|native_decide)\b|^\s*axiom\s", re.M)
sources = []
for top, dirs, files in os.walk("comparison"):
    dirs[:] = [d for d in dirs if d != ".lake"]
    sources += [Path(top, f) for f in files if f.endswith(".lean")]
if len(sources) < 12:
    sys.exit("Missing sources of the running comparison")
for source in sorted(sources):
    if bad.search(re.sub(r"/-.*?-/|--[^\n]*", "", source.read_text(), flags=re.S)):
        sys.exit(f"Forbidden construct in {source}")
# The formal scope paragraph of Appendix H cites each input declaration by its line range.
lines = Path("comparison/RunningComparison/Input.lean").read_text().splitlines() + [""]
anchors = set()
for decl in ("def Approximation ", "structure FiniteIdentities ", "structure FiniteModel ",
             "def UpstreamFiniteApproximation "):
    starts = [i for i, line in enumerate(lines) if line.startswith(decl)]
    if len(starts) != 1:
        sys.exit(f"Expected one {decl.strip()} in RunningComparison/Input.lean")
    end = next(i for i in range(starts[0], len(lines)) if not lines[i].strip())
    anchors.add(f"{starts[0] + 1}--{end}" if end > starts[0] + 1 else str(end))
appendix = Path("paper/memory/appendix/comparison.tex").read_text()
scope = re.search(r"\\paragraph\{Formal scope\.\}(.*?)(?=\\paragraph|\\section|\\subsection|\Z)", appendix, re.S)
if not scope or r"\texttt{RunningComparison/Input.lean}" not in scope[1]:
    sys.exit("Appendix H must locate the input in RunningComparison/Input.lean")
cited = set(re.findall(r"\d+(?:--\d+)?", re.sub(r"\\(?:ref|cite)\{[^}]*\}", "", scope[1])))
if cited != anchors:
    sys.exit(f"Appendix H cites lines {sorted(cited)} of RunningComparison/Input.lean, not {sorted(anchors)}")
examples = re.findall(r"^```lean\n(.*?)^```$", Path("paper/memory/README.md").read_text(), re.M | re.S)
if len(examples) != 1 or "import RunningComparison\n" not in examples[0] \
        or "c_running_eq_c_adaptive_of" not in examples[0]:
    sys.exit("Expected one Lean example of the comparison in the memory guide")
Path(sys.argv[2]).write_text(examples[0])
PY
(cd comparison && lake env lean -DautoImplicit=false -DwarningAsError=true "$guide")
echo "The running comparison builds on the intended load path and the memory guide example compiles."

python3 -IB - <<'PY'
from pathlib import Path
import sys

sys.path.insert(0, "scripts")
from check_papers import Paper, check_papers, declarations, qualified

audited = declarations(Path("Verify.lean"))
# Theorem 12 and its consequences at C are checked in the nested package under (FA).
nested = qualified(Path("comparison/Verify.lean"), ("RunningComparison", "ProphetSeparation"))
comparison = {name.removeprefix("ProphetSeparation.") for name in nested if name.startswith("ProphetSeparation.")}
if audited & comparison:
    sys.exit(f"Declarations verified twice: {sorted(audited & comparison)}")
audited |= comparison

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
    "adaptivity", Path("paper/adaptivity/prophet-secretary-adaptivity.tex"), required, supporting,
    phrases=(r"\newcommand{\Clowfrac}{720/1000}", r"\newcommand{\Cupper}{0.722635386}",
              r"\newcommand{\FirstUpper}{0.722260}", r"\newcommand{\Wall}{0.7223}",
              r"\newcommand{\Margin}{10^{-11}}"),
    counts=(27, 112),
)
memory = Paper(
    "memory", Path("paper/memory/prophet-secretary-memory.tex"),
    required={
        "thm:poly": (
            "Online.Direct.exists_controller_ge_of_directBits Online.Direct.directBits_le "
            "PolyMemory.rank_only_relative PolyMemory.rank_only_relative_seeded"
        ),
        "thm:eptas": "EPTAS.computed_eptas",
        "thm:flags": "Flags.D_zero Flags.c_adaptive_div_le_D Flags.c_adaptive_div_le_D_refined",
        "thm:proxy": "Flags.exists_proxy_bounds Flags.proxy_sharp Flags.sharpBound_limit",
        "thm:six": (
            "Online.Six.online_eq Online.Six.bit_upper Online.Six.bit_attains Online.Six.three_attains "
            "Online.Six.reward_add_gap_le_online"
        ),
        "thm:phi": "OneFlag.flag_optimal OneFlag.sup_lt_flag OneFlag.sup_ratio OneFlag.mixture",
        "thm:uniform": (
            "Online.exact_counts Online.exists_controller_ge_of_lawTypes Online.one_law_bits "
            "Online.fixed_law_bits WidthBarrier.predictor Online.sure_strip Online.two_law_regret"
        ),
        "thm:index": (
            "PolyMemory.augmented_index PolyMemory.rank_only_lower PolyMemory.rank_only_relative "
            "PolyMemory.rank_only_lower_seeded PolyMemory.rank_only_relative_seeded"
        ),
        "thm:existence": "WidthBarrier.sliceLimit_nonempty WidthBarrier.baseGame_nonempty",
        "thm:hard": (
            "WidthBarrier.hard_family_running WidthBarrier.Obstruction.seeded "
            "WidthBarrier.memory_deficit_running WidthBarrier.joint_obstruction_running "
            "WidthBarrier.memoryBound_zero_one Flags.D_le_memoryBound WidthBarrier.memoryBound_le_c_adaptive "
            "Flags.running_deficit c_adaptive_le_c_running WidthBarrier.hard_family_at_C_of "
            "Flags.adaptive_deficit_at_C_of WidthBarrier.memory_deficit_at_C_of "
            "WidthBarrier.joint_obstruction_at_C_of"
        ),
        "thm:rates": (
            "WidthBarrier.matching_rates_at_C_of WidthBarrier.upper_budgets "
            "WidthBarrier.upper_rates WidthBarrier.hard_family_running"
        ),
        "lem:finite-limits": "",
        "thm:exact": "c_running_le_c_adaptive_of c_running_eq_c_adaptive_of",
        "lem:run-cap": "WidthBarrier.running_competitor WidthBarrier.capped_optimum",
        "lem:run-stream": "WidthBarrier.stream_clock WidthBarrier.stream_bound",
        "lem:run-opt": "WidthBarrier.optimum_exists",
        "lem:run-variation": (
            "WidthBarrier.lowerSlopes WidthBarrier.Variation.Move.online_lim "
            "WidthBarrier.Variation.response_eq_score WidthBarrier.Variation.response_price"
        ),
        "lem:run-contact": "WidthBarrier.Variation.stationary",
        "lem:run-bottom": "WidthBarrier.Optimum.crossings WidthBarrier.bottom_geometry",
        "lem:run-rows": "WidthBarrier.RowGeometry.rows",
        "lem:run-slices": "WidthBarrier.shrinking_slices",
        "lem:sign": "SignCert.sign SignCert.depletion_neg",
        "lem:one-bit": "WidthBarrier.one_bit",
        "lem:transfer": "Flags.Board.comparison Flags.Board.schedule Flags.padding_bound Flags.transfer",
        "lem:sampling": "Online.Market.compare Online.Market.error",
        "lem:reserve": "Online.Market.deletion Online.Market.parameters Online.Market.payoff",
        "lem:prediction": "WidthBarrier.predictor",
        "lem:regret": "Online.sure_strip Online.two_law_regret",
        "lem:horizon": "Online.Direct.Horizon.short",
        "lem:exchange": "Online.Direct.Game.swaps",
        "lem:crossing": (
            "Online.Direct.covariance Online.Direct.phase_loss Online.Direct.Plan.action_total"
        ),
        "lem:ideal": "Online.Direct.Plan.ideal",
        "lem:encoding": "Online.Direct.Plan.encoding Online.Direct.Plan.guarantee",
        "lem:decode": "PolyMemory.Design.query_margin PolyMemory.Design.separated_query",
        "lem:cut": "PolyMemory.tagged_cut",
        "lem:advice": "PolyMemory.augmented_index PolyMemory.Design.finite_regret",
        "lem:balance": "WidthBarrier.hazard_deriv WidthBarrier.post_reward WidthBarrier.pending_reward",
        "lem:expansion": (
            "WidthBarrier.unrounded_prophet_error WidthBarrier.slice_expansion "
            "WidthBarrier.reference_depletion"
        ),
        "lem:switch": (
            "WidthBarrier.performance_identity WidthBarrier.hybrid_path "
            "WidthBarrier.ordinary_performance"
        ),
        "lem:center": (
            "WidthBarrier.suffixMean_error WidthBarrier.centered_continuation WidthBarrier.count_moments"
        ),
        "lem:matching": "WidthBarrier.hidden_matching_average WidthBarrier.status_matching",
        "lem:strip": (
            "WidthBarrier.strip_integral WidthBarrier.strip_improvement WidthBarrier.rounded_instance "
            "WidthBarrier.BaseGame.hard"
        ),
    },
    support=set(),
    phrases=(
        r"Write $V(I)$ for the best online expected payment.", r"(1-\eps)V(I)$ on", "every finite-support input",
        r"10^{30}\eps^{-1}(1+\ln(1/\eps))^6$ bits without free flags",
        r"\newcommand{\Cr}{C_{\mathrm{run}}}", r"This proves $\Cr\le C$ under (FA).",
        "A base game G comprises all these data, including the negative\nslice.",
        r"The transfer to $C$ uses (FA), the explicit input to Theorem~\ref{thm:exact}.",
        r"\gamma=1/(32000u)", r"2\gamma^2(1-\gamma)-\gamma^2/2\ge\gamma^2",
        r"Theorem~\ref{thm:existence} supplies G unconditionally.",
        r"B(0,1)=\cf=D_0", r"B(0,1)+10^{-11}\le C", "without using the running game.",
        "Lean checks that the charged bill covers the itemized step counts and computes every arithmetic charge at actual operand widths.",
    ),
    conditions={
        "thm:eptas": (
            r"rational $0<\eps<1$", r"k_\eps=\lceil1/\eps\rceil", r"empty instance with $V=0$",
            r"\mathrm{flagLimit}(k_\eps)=4(100k_\eps)^{5+4000k_\eps}",
            r"(1-\eps)V\le\mathrm{lo}\le\E[\text{payment of }\pi]\le V\le\mathrm{hi}",
            r"\mathrm{hi}-\mathrm{lo}\le\eps V", "charged word model of Appendix",
            r"\mathrm{parameterCost}(k_\eps)(L_{\rm in}+1)^{84}",
            r"10^6\bigl(5(400k_\eps+2^{\mathrm{flagLimit}(k_\eps)}+100)\bigr)^{84}",
        ),
        "thm:poly": (
            r"0<\theta<1/6", r"\Omega_\theta(\eps^{-\theta})", r"\soft(\eps^{-1})",
            "a deterministic rule with rank as its only clock", "visible arrival dates",
            "independent randomization",
        ),
        "thm:flags": (r"D_0=\cf", r"1\le m_f<k", r"1+(1+1/m_f)/(8(k-m_f))", r"1+1/(4k)"),
        "thm:proxy": (r"P/P'_K-1", r"\lim_{k\to\infty} kR_k=1/8"),
        "thm:six": ("V=231/256", "3461/3840", "1/960"),
        "thm:phi": ("p=1/65536", "b=p/2", r"\rho=29/262144", "32767", "strictly less than $0.889471V$"),
        "thm:uniform": (
            r"0<\eps<1", r"\eta=\eps/100", "Using rank as the only clock",
            r"\left\lfloor4\eta^{-9}(\eta^{-12})^{\min(r,\lceil4/\eta\rceil)}\right\rfloor",
            r"(1-\eps)V", r"(r-1)\lceil\log_2(n+1)\rceil", r"r\lceil\log_2(F+1)\rceil",
            r"r\ge2", r"\Theta_r(\log_2 T)", r"including $\eps=0$", "For $r=1$ it is zero.",
        ),
        "thm:index": (r"\beta>6", r"n=2gL+a+1+z", r"V(I)-W\ge\delta", r"W\le(1-\delta)V(I)",
                      r"\delta=c g^{-\beta}/L^2", "independent randomization and arrival dates"),
        "thm:existence": (
            "There is a base game G.", "positive drift, bounded atomless marks", r"$J_\nu<0$",
        ),
        "thm:hard": (
            "\\status{Lean; transfer under (FA)}\nThere are integers " r"$Q,m_0\ge4$", r"$N\ge Qm$",
            r"$k\le\alpha m$",
            r"$1\le S\le m^\chi$", r"\Cr-c/m", r"B(k,S)\le \Cr-\frac{a_0}{1+k+S^{s_0}}",
            r"$B(0,S)<\Cr$", r"$\Cr-B(k,1)\ge c_0/(1+k)$",
            r"Under (FA), both obstructions transfer from $\Cr$ to $C$.",
            r"c_0/(1+k)\le C-D_k\le C/(4k+1)",
        ),
        "thm:rates": (
            r"d_0\ge3", r"T=\min(n,1/\eps)", r"T=n$ at $\eps=0", r"$(C-\eps)P$ unconditionally.",
            r"arrival dates. For $(\Cr-\eps)P$ the necessary budgets are",
            r"Under (FA) the lower bounds hold for $(C-\eps)P$",
            "Both constructions ignore\narrival dates.", r"\Omega(\log_2 T)", r"\Omega(T)",
        ),
        "lem:finite-limits": (r"Assume (FI).", r"O_m\to\Yc{}(1)", r"P_m\to R"),
        "thm:exact": (r"Assume (FA).", r"Moreover $\Cr=C$."),
        "lem:one-bit": ("except possibly one have the same law", "without free records"),
        "lem:transfer": (r"u\ge1", r"W(S_0)\ge V_*(S_0)-\frac{u-1}{2M}", "For $u=0$"),
        "lem:sampling": (r"\sum_{\ell=1}^H\sqrt{\eta^5\Delta_\ell/\ell}\le6\eta",),
        "lem:reserve": (r"earns at least $1-100\eta$",),
        "lem:prediction": (r"m\ge2", r"H=\lfloor\log_2 m\rfloor", r"H\mathcal A^2\le8m\ln w"),
        "lem:regret": (
            r"even $u\ge2$", r"Z\ge901u", "single input", "exactly two laws", r"0<V\le1",
            r"900k\le u", r"\ln(S+1)\le\lfloor\log_2 u\rfloor/7200", r"(1/(32000u))^2",
        ),
        "lem:horizon": (r"U([n])\ge1-2\eta",),
        "lem:exchange": (r"e>0", r"s\ge e", r"G_i(z_u)+G_j(z_u)", r"\le2\tau"),
        "lem:crossing": (r"8\kappa\tau", r"\eta/2",),
        "lem:ideal": (r"U([n])-2\varpi\xi-\eta/2",),
        "lem:encoding": (r"\varpi\xi", r"1-4\eta"),
        "lem:decode": ("different $N_i$", r"separated by at least $40\Delta$"),
        "lem:cut": (
            r"p_*=(1-\alpha)^{a/2}/((a+1)\binom{a}{a/2})", r"\alpha/12", r"A\ge\alpha g/24",
        ),
        "lem:advice": (
            r"\gamma=\alpha/12", r"0<\zeta<1/4", r"H_2(\zeta)<\gamma/8",
            r"S\le(L+1)^{\gamma\alpha g/192}", r"\frac{\zeta\alpha g}{48}", r"\frac{\Delta}{g(R+1)}",
        ),
        "lem:balance": (r"Given G", r"\E\pi-v_0=\E_s\int_{t_0}^1 Z_s^f(t)", r"-\Phi(v_s(t))"),
        "lem:expansion": (r"Given G", r"|P-R|\le(d+|R-d|)/N", r"\le K_G(m^{-2}+N^{-1})"),
        "lem:switch": (r"given G", r"\E Y_{\rm ctl}-\E\pi=\sum_j\E[I_j(u_j-u_j^0)(x_j-F_j)]"),
        "lem:center": (
            r"Given G", r"F_j-v_*=a_1(w-M_1h)+e", r"\E|e|=O(N^{-1/2}+m^{-1})",
            r"\E|F_j-v_*|^4=O(m^{-2})",
        ),
        "lem:matching": (
            r"Given G", r"\frac{\sqrt k}2", r"\frac{m}{2\sqrt{N-k-1}}",
            r"\mathcal L=\sqrt{8m\ln(S+1)/\lfloor\log_2m\rfloor}",
        ),
        "lem:strip": (r"Given G", r"\rho>0", r"\frac{1+\sqrt k+\mathcal L}m", r"\frac1{m^2\rho^2}"),
        "lem:run-cap": (
            r"sufficiently large $M$", r"\lambda_*\le M", "below $0.723$", r"$V_{\rm run}=1$, $d>0$", r"$a<c\le1$",
        ),
        "lem:run-stream": (r"$d>0$", r"H_0=\Xc{}(1)", r"R_0=d+\int_0^\infty(1-e^{-p(z)})\,dz\le1.344H_0"),
        "lem:run-opt": (
            r"$\Cr$ is attained", r"$K=1$, $d>0$", r"0<\pi_0\le3.5", r"0<a_*\le0.724",
            r"\Xc{}(a_*)=a=F(a_*)", r"F(a_*)\le0.724E(a_*)", r"0.038F(1)\le F(a_*)E(1)",
        ),
        "lem:run-variation": (
            r"\sigma=dE(1)/2", r"\langle1\rangle", r"\int_0^{a_*} S_{\Yc{}}(h,1)\,dh",
            r"$\mu=\delta_c$ for $c>a$ or $\mu=-\Lambda$", r"right derivative at zero is $\int L\,d\mu$",
        ),
        "lem:run-contact": (
            "The intensity is atomless", r"\langle1\rangle=\rho", r"\int_0^{a_*}S_{\Yc{}}(h,1)\,dh=\rho E(1)",
            r"c\in\operatorname{supp}\Lambda", r"c>a", r"L(c)=\rho H_a(c)", r"L'(c)=\rho e^{-p(c)}",
        ),
        "lem:run-bottom": (
            r"\Yc{}(b_*)=v", r"0<b_*<1", r"0\le h<1", r"$\Xc{}(h)<v$ exactly when $h<d_*$",
        ),
        "lem:run-rows": (
            r"S_*=S_{\Yc{}}(b_*,1)>0", r"\int_0^1 Wc_1=\int_0^1 Wc_2=0", r"=S_*\int_0^1 Wj",
        ),
        "lem:run-slices": (
            r"probability slices $\nu_i$", r"each dominated by $\Lambda$", r"J_{\nu_i}\longrightarrow",
            r"(v-v_s(t))_+\big(A_{\delta_v,s}(t)-1/2\big)",
        ),
        "lem:sign": (
            r"0<\pi_0\le3.5", r"0<a_*\le0.724", r"0<b_*\le1", r"F(a_*)\le0.724E(a_*)", r"0.038F(1)\le F(a_*)E(1)",
            r"\int_0^1 Wc_1=\int_0^1 Wc_2=0", r"\int_0^1 Wj<0",
        ),
    },
    counts=(42, 106),
    # Lemma H.1 is checked in the nested package from the finite identities alone.
    nested={"lem:finite-limits": "online_limit prophet_limit ratio_limit"},
    nested_space="RunningComparison",
)
unaudited = {f"RunningComparison.{n}" for v in memory.nested.values() for n in v.split()} - nested
if unaudited:
    sys.exit(f"The memory paper names unaudited nested declarations: {sorted(unaudited)}")
# The remaining checked proof steps are not paper citations.
verifier_only = memory_checks - memory.inventory()
check_papers([adaptivity, memory], audited, verifier_only, [Path("paper"), Path("paper2")])
PY

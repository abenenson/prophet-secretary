#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lake build --wfail
log=$(mktemp)
trap 'rm -f -- "$log"' EXIT
lake env lean -DautoImplicit=false -DwarningAsError=true Verify.lean | tee "$log"
python3 - "$log" <<'PY'
from pathlib import Path
import re
import sys

expected = re.findall(r"^#print axioms (ProphetSeparation\.[\w.]+)$",
                      Path("Verify.lean").read_text(), re.M)
if len(expected) != len(set(expected)):
    sys.exit("Duplicate declarations in Verify.lean")
axiom = r"(?:propext|Classical\.choice|Quot\.sound)"
allowed = rf"depends on axioms:\s*\[\s*{axiom}(?:\s*,\s*{axiom})*\s*\]"
report = rf"'(ProphetSeparation\.[\w.]+)'\s+(?:{allowed}|does not depend on any axioms)"
names = []
for entry in re.split(r"\n(?=')", Path(sys.argv[1]).read_text().strip()):
    match = re.fullmatch(report, entry.strip())
    if not match:
        sys.exit(f"Invalid axiom report: {entry!r}")
    names.append(match[1])
if sorted(names) != sorted(expected):
    sys.exit(f"Expected exactly one report per declaration, got {names}")
print(f"Verified {len(names)} axiom reports.")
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
for source in [Path("ProphetSeparation.lean"), Path("Verify.lean"), *sources]:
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

# Both namespaces can be opened together without hiding the polynomial constant.
lake env lean -DautoImplicit=false -DwarningAsError=true --stdin <<'LEAN'
module
import Mathlib.Algebra.Polynomial.Basic
import ProphetSeparation

open ProphetSeparation Polynomial

#check C
example : (C : ℝ →+* Polynomial ℝ) = Polynomial.C := rfl
example : c_first + 1 / 10^11 ≤ c_adaptive := c_first_add_le_c_adaptive
example : c_adaptive = c_finite := c_adaptive_eq_c_finite
example : c_poisson ≤ 722635386 / 10^9 := poisson_ceiling
LEAN
echo "Polynomial and ProphetSeparation imports compile together."

python3 -IB - <<'PY'
from pathlib import Path
import re
import sys

audited = set(re.findall(r"^#print axioms ProphetSeparation\.([\w.]+)$",
                         Path("Verify.lean").read_text(), re.M))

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

expected = supporting.union(*(value.split() for value in required.values()))
if audited != expected:
    sys.exit(f"Verify.lean differs from the paper inventory. "
             f"Missing {sorted(expected - audited)}, extra {sorted(audited - expected)}")

def citations(text):
    return {name.replace(r"\_", "_") for name in re.findall(r"\\lean\{([^}]*)\}", text)}

def uncomment(path):
    return re.sub(r"(?<!\\)%[^\n]*", "", path.read_text())

tex = Path("paper/prophet-secretary-adaptivity.tex")
body = uncomment(tex)
paper = "\n".join(uncomment(path) for path in sorted(tex.parent.rglob("*.tex")))
cited = citations(paper)
errors = []
if cited - audited:
    errors.append(f"Paper cites unaudited declarations: {sorted(cited - audited)}")

# The policy comparisons and their supporting lemmas may be in separate files.
results = {}
for m in re.finditer(r"\\begin\{(theorem|proposition|lemma|corollary)\}", paper):
    label = re.match(r"\s*(?:\[[^]]*\]\s*)?\\label\{([^}]+)\}", paper[m.end():])
    if not label:
        sys.exit(f"Unlabelled result near {paper[m.start():m.start()+80]!r}")
    key = label[1]
    if key in results:
        errors.append(f"Repeated result label: {key}")
    results[key] = m[1].title()
if results.keys() != required.keys():
    errors.append(f"Results without a Lean mapping: {sorted(results.keys() - required.keys())}")
    errors.append(f"Mappings without a result: {sorted(required.keys() - results.keys())}")

marker = r"\label{tab:lean}"
if body.count(marker) != 1:
    sys.exit("Expected one verification table")
table = body[body.index(marker):body.index(r"\end{table}", body.index(marker))]
rows = {}
for row in table.split(r"\\"):
    ref = re.search(r"(Theorem|Proposition|Lemma|Corollary)~\\ref\{([^}]+)\}", row)
    if not ref:
        continue
    key = ref[2]
    if results.get(key) != ref[1] or key in rows:
        errors.append(f"Unexpected or duplicate verification row: {key}")
    rows[key] = citations(row)
for key, names in required.items():
    missing = set(names.split()) - rows.get(key, set())
    if missing:
        errors.append(f"Verification row {key} omits {sorted(missing)}")
for macro in (r"\newcommand{\Clowfrac}{720/1000}", r"\newcommand{\Cupper}{0.722635386}",
              r"\newcommand{\FirstUpper}{0.722260}", r"\newcommand{\Wall}{0.7223}",
              r"\newcommand{\Margin}{10^{-11}}"):
    if macro not in body:
        errors.append(f"Paper must contain {macro}")
if errors:
    sys.exit("\n".join(errors))
print(f"Verified {len(rows)} result rows and {len(cited)} distinct Lean citations.")
PY

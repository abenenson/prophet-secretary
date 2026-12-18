"""Audit a fixed inventory for each paper and one shared Lean verification run.

Imported by the verification stage of bash scripts/check.sh.
"""

from dataclasses import dataclass, field
from pathlib import Path
import re


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def declarations(path):
    lines = [s for s in path.read_text().splitlines() if re.match(r"\s*#print\s+axioms\b", s)]
    names = []
    for line in lines:
        match = re.fullmatch(r"#print axioms ProphetSeparation\.([\w.]+)", line)
        require(match, f"{path}: invalid verification entry {line!r}")
        names.append(match[1])
    require(len(names) == len(set(names)), f"{path}: duplicate verification entry")
    return set(names)


def qualified(path, namespaces):
    """Return the fully qualified entries of a nested package's axiom index."""
    spaces = "|".join(map(re.escape, namespaces))
    lines = [s for s in path.read_text().splitlines() if re.match(r"\s*#print\s+axioms\b", s)]
    names = []
    for line in lines:
        match = re.fullmatch(rf"#print axioms ((?:{spaces})\.[\w.]+)", line)
        require(match, f"{path}: invalid verification entry {line!r}")
        names.append(match[1])
    require(names, f"{path}: empty verification index")
    require(len(names) == len(set(names)), f"{path}: duplicate verification entry")
    return set(names)


def check_qualified_reports(text, expected):
    """Check one report per qualified entry, using only the three standard axioms."""
    axiom = r"(?:propext|Classical\.choice|Quot\.sound)"
    allowed = rf"depends on axioms:\s*\[\s*{axiom}(?:\s*,\s*{axiom})*\s*\]"
    report = rf"'([\w.]+)' (?:{allowed}|does not depend on any axioms)"
    names = []
    for entry in re.split(r"\n(?=')", text.strip()):
        match = re.fullmatch(report, entry.strip())
        require(match, f"Invalid axiom report: {entry!r}")
        names.append(match[1])
    require(sorted(names) == sorted(expected), "Expected exactly one report per verified declaration")
    print(f"Verified {len(names)} axiom reports.")


def check_reports(text, expected):
    """Check output once globally, including the stronger replay requirement."""
    certificate = "SignCert.Checker.certificate_ok"
    require(certificate in expected, "Missing depletion certificate in verification index")
    axiom = r"(?:propext|Classical\.choice|Quot\.sound)"
    allowed = rf"depends on axioms:\s*\[\s*{axiom}(?:\s*,\s*{axiom})*\s*\]"
    free = "does not depend on any axioms"
    report = rf"'ProphetSeparation\.([\w.]+)' ({allowed}|{free})"
    names = []
    for entry in re.split(r"\n(?=')", text.strip()):
        match = re.fullmatch(report, entry.strip())
        require(match, f"Invalid axiom report: {entry!r}")
        if match[1] == certificate:
            require(match[2] == free, "The depletion certificate replay must be axiom-free.")
        names.append(match[1])
    require(sorted(names) == sorted(expected), "Expected exactly one report per verified declaration")
    print(f"Verified {len(names)} axiom reports.")


@dataclass
class Paper:
    key: str
    root: Path
    required: dict[str, str]
    support: set[str]
    phrases: tuple[str, ...] = ()
    counts: tuple[int, int] | None = None
    # Phrases local to a result keep a hypothesis in another section from satisfying it.
    conditions: dict[str, tuple[str, ...]] = field(default_factory=dict)
    # Results checked in a nested package: each row names exactly these declarations in
    # the clause "In \texttt{<space>}: \texttt{a}, \texttt{b}".
    nested: dict[str, str] = field(default_factory=dict)
    nested_space: str = ""

    def inventory(self):
        return self.support.union(*(names.split() for names in self.required.values()))


# Resolve literal inputs relative to the paper's compilation directory.
INPUT = re.compile(r"\\(?:input|include)\b(?:\s*\{([-\w./]+)\})?")
UNSUPPORTED = re.compile(r"\\(?:includeonly|inputIfFileExists|InputIfFileExists|subfile|import|subimport)\b")
PREFIX = {"theorem": "thm", "proposition": "prop", "lemma": "lem", "corollary": "cor"}
RESULT = re.compile(r"\\begin\{(theorem|proposition|lemma|corollary)\}")
REF = re.compile(r"(Theorem|Proposition|Lemma|Corollary)(?:~|\s)+\\ref\{([^}]+)\}")
MARKER = r"\label{tab:lean}"


def expand(paper, owners):
    root = paper.root.resolve()
    prefix = f"{paper.key} ({paper.root})"
    require(root.with_suffix(".pdf").is_file(), f"{prefix}: missing PDF")

    def read(path, stack):
        require(path.is_relative_to(root.parent), f"{prefix}: escaping input {path}")
        require(path not in stack, f"{prefix}: cyclic input {path}")
        require(path.is_file(), f"{prefix}: missing input {path}")
        owner = owners.setdefault(path, paper.key)
        require(owner == paper.key, f"{prefix}: input shared with {owner}: {path}")
        body = re.sub(r"(?<!\\)((?:\\\\)*)%[^\n]*", r"\1", path.read_text())
        require(not UNSUPPORTED.search(body), f"{prefix}: unsupported include in {path}")

        def include(match):
            name = match[1]
            require(name, f"{prefix}: expected a literal braced input in {path}")
            if not name.endswith(".tex"):
                name += ".tex"
            return "\n" + read((root.parent / name).resolve(), (*stack, path)) + "\n"

        return INPUT.sub(include, body)

    return read(root, ())


def citations(text):
    names = re.findall(r"\\lean\s*\{([^{}]+)\}", text)
    require(len(names) == len(re.findall(r"\\lean\b(?!\})", text)), "Malformed Lean citation")
    return {name.replace(r"\_", "_") for name in names}


def nested_names(row, space):
    clauses = re.findall(r"In \\texttt\{" + re.escape(space) + r"\}:\s*((?:\\texttt\{[^{}]+\}[,\s]*(?:and\s+)?)+)",
                         row) if space else []
    require(len(clauses) <= 1, f"Repeated nested clause in {row[:80]!r}")
    names = re.findall(r"\\texttt\{([^{}]+)\}", clauses[0]) if clauses else []
    require(len(names) == len(set(names)), f"Repeated nested name in {row[:80]!r}")
    return {name.replace(r"\_", "_") for name in names}


def compare(actual, expected, heading):
    require(actual == expected, f"{heading}: missing {sorted(expected-actual)}, extra {sorted(actual-expected)}")


def audit(paper, text):
    prefix = f"{paper.key} ({paper.root})"
    require(paper.required and all(v.split() or k in paper.nested for k, v in paper.required.items()),
            f"{prefix}: empty verification inventory")
    require(all(v.split() for v in paper.nested.values()) and (paper.nested_space or not paper.nested)
            and paper.nested.keys() <= paper.required.keys(), f"{prefix}: invalid nested inventory")
    for phrase in paper.phrases:
        require(phrase in text, f"{prefix}: missing required text {phrase!r}")
    cited = citations(text)
    unknown = cited - paper.inventory()
    require(not unknown, f"{prefix}: unapproved citations {sorted(unknown)}")

    kinds = {}
    for match in RESULT.finditer(text):
        suffix = text[match.end():]
        label = re.match(r"\s*(?:\[[^]]*\]\s*)?\\label\{([^}]+)\}", suffix)
        require(label, f"{prefix}: unlabelled {match[1]} near {suffix[:60]!r}")
        key = label[1]
        require(key not in kinds, f"{prefix}: repeated result {key}")
        require(key.startswith(PREFIX[match[1]] + ":"), f"{prefix}: wrong kind for {key}")
        kinds[key] = match[1].title()
        body, end, _ = suffix.partition(r"\end{" + match[1] + "}")
        require(end and not RESULT.search(body), f"{prefix}: unclosed result {key}")
        for phrase in paper.conditions.get(key, ()):
            require(phrase in body, f"{prefix}: {key} missing condition {phrase!r}")
    compare(kinds.keys(), paper.required.keys(), f"{prefix}: result labels")
    require(paper.conditions.keys() <= kinds.keys(), f"{prefix}: condition for unknown result")

    require(text.count(MARKER) == 1, f"{prefix}: expected one verification table marker")
    before, _, after = text.partition(MARKER)
    start, stop = r"\begin{table}", r"\end{table}"
    require(before.rfind(start) > before.rfind(stop), f"{prefix}: marker outside table")
    table, end, _ = after.partition(stop)
    require(end and start not in table, f"{prefix}: unclosed verification table")
    rows = {}
    for row in table.split(r"\\"):
        refs = REF.findall(row)
        if not refs:
            require(not citations(row), f"{prefix}: unlabelled verification row {row[:80]!r}")
            continue
        require(len(refs) == 1, f"{prefix}: ambiguous verification row {refs}")
        kind, key = refs[0]
        require(key not in rows, f"{prefix}: duplicate row {key}")
        require(kinds.get(key) == kind, f"{prefix}: unexpected result or kind for {key}")
        rows[key] = citations(row)
        compare(nested_names(row, paper.nested_space), set(paper.nested.get(key, "").split()),
                f"{prefix}: nested declarations in row {key}")
    compare(rows.keys(), kinds.keys(), f"{prefix}: verification rows")
    for key, names in paper.required.items():
        missing = set(names.split()) - rows[key]
        require(not missing, f"{prefix}: row {key} omits {sorted(missing)}")
    counts = len(rows), len(cited)
    if paper.counts is not None:
        require(counts == paper.counts, f"{prefix}: expected counts {paper.counts}, got {counts}")
    print(f"{paper.key}: verified {len(rows)} result rows and {len(cited)} distinct Lean citations.")
    return counts


def check_papers(papers, audited, verifier_only, directories):
    """Enable papers explicitly. An absent manuscript cannot silently disable its checks."""
    keys = {paper.key for paper in papers}
    require(keys and len(keys) == len(papers), "Expected distinct paper keys")
    expected = verifier_only.union(*(p.inventory() for p in papers))
    compare(audited, expected, "Verify.lean differs from paper and verifier inventories")
    owners = {}
    for paper in papers:
        audit(paper, expand(paper, owners))
    sources = {f.resolve() for d in directories for f in d.rglob("*.tex")}
    compare(owners.keys(), sources, "TeX inputs and registered paper sources")

"""Regression checks for independent paper inventories and the shared axiom log.

Run python3 -IB -m unittest discover -s scripts -p test_check_papers.py.
"""

from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from check_papers import (Paper, check_papers, check_qualified_reports, check_reports, declarations,
                          qualified)


ROW = r"Theorem~\ref{thm:wall} & \lean{Second.entry}, \lean{Shared.name}\\"
SOURCE = r"""
\begin{theorem}[Example]\label{thm:wall}
Assume H.
\end{theorem}
\begin{table}
\label{tab:lean}
""" + ROW + r"""
\end{table}
"""


class PaperChecks(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)
        # Both papers use exactly the same result and table labels.
        self.papers = []
        for name in ("First", "Second"):
            root = self.dir / f"{name}.tex"
            root.write_text(r"\input{" + name + "-rows} % " + r"\input{ignore}")
            root.with_suffix(".pdf").touch()
            (self.dir / f"{name}-rows.tex").write_text(SOURCE.replace("Second", name))
            self.papers.append(Paper(name, root, {"thm:wall": name + ".entry"},
                                     {"Shared.name"}, conditions={"thm:wall": ("Assume H.",)}))
        self.audited = {"First.entry", "Second.entry", "Shared.name"}
        self.rows = self.dir / "Second-rows.tex"

    def check(self):
        with redirect_stdout(StringIO()):
            check_papers(self.papers, self.audited, set(), [self.dir])

    def test_isolation(self):
        self.check()
        for old, new, error in (
            (ROW, "", "verification rows"),
            ("Theorem~", "Lemma~", "unexpected result or kind"),
            ("Second.entry", "First.entry", "unapproved citations"),
            (ROW, ROW + ROW, "duplicate row"),
            (ROW, r"Theorem~\ref{thm:wrong} & " + ROW, "ambiguous"),
            (r"\label{thm:wall}", "", "unlabelled theorem"),
            ("tab:lean}", r"tab:lean}\label{tab:lean}", "one verification table"),
            (r"\end{table}", "", "unclosed verification table"),
            ("Second.entry", "Shared.name", "omits"),
            ("Assume H.", "", "missing condition"),
        ):
            with self.subTest(error=error), self.assertRaisesRegex(SystemExit, error):
                self.rows.write_text(SOURCE.replace(old, new))
                self.check()
        self.rows.write_text(SOURCE)
        self.check()

    def test_nested(self):
        nested = r"Lemma~\ref{lem:limits} & In \texttt{Nested}: \texttt{a\_limit}, \texttt{b}\\"
        source = SOURCE.replace(r"\begin{table}", "\\begin{lemma}\\label{lem:limits}\n\\end{lemma}\n\\begin{table}")
        self.papers[1].required["lem:limits"] = ""
        self.papers[1].nested = {"lem:limits": "a_limit b"}
        self.papers[1].nested_space = "Nested"
        self.rows.write_text(source.replace(ROW, ROW + nested))
        self.check()
        for old, new, error in (
            (r", \texttt{b}", "", "nested declarations"),
            (r"\texttt{b}", r"\texttt{b}, \texttt{c}", "nested declarations"),
            (r"\texttt{b}", r"\texttt{b}, \texttt{b}", "Repeated nested name"),
            (r"In \texttt{Nested}: ", "", "nested declarations"),
        ):
            with self.subTest(error=error), self.assertRaisesRegex(SystemExit, error):
                self.rows.write_text(source.replace(ROW, ROW + nested.replace(old, new)))
                self.check()
        self.papers[1].nested = {"lem:limits": ""}
        with self.assertRaisesRegex(SystemExit, "invalid nested inventory"):
            self.check()

    def test_inputs(self):
        for change, error in (
            (r"\input{missing}", "missing input"),
            (r"\include{Second.tex}", "cyclic input"),
            (r"\input{../outside}", "escaping input"),
            (r"\input{\name}", "literal braced input"),
            (r"\input{First-rows}", "input shared"),
        ):
            with self.subTest(error=error), self.assertRaisesRegex(SystemExit, error):
                self.rows.write_text(change)
                self.check()
        self.rows.write_text(SOURCE)
        root = self.papers[1].root
        for path, error in ((root.with_suffix(".pdf"), "missing PDF"), (root, "missing input")):
            old = path.read_bytes()
            path.unlink()
            with self.assertRaisesRegex(SystemExit, error):
                self.check()
            path.write_bytes(old)
        (self.dir / "extra.tex").touch()
        with self.assertRaisesRegex(SystemExit, "registered paper sources"):
            self.check()

    def test_axioms(self):
        cert = "SignCert.Checker.certificate_ok"
        names = {cert, "Other"}
        text = (f"'ProphetSeparation.{cert}' does not depend on any axioms\n"
                "'ProphetSeparation.Other' depends on axioms: [propext]")
        with redirect_stdout(StringIO()):
            check_reports(text, names)
        for bad in (text.replace("propext", "extra"),
                    text.replace("does not depend on any axioms", "depends on axioms: [propext]"),
                    text.splitlines()[1], text + "\n" + text):
            with self.subTest(bad=bad), self.assertRaises(SystemExit):
                check_reports(bad, names)
        with self.assertRaises(SystemExit):
            check_reports(text.splitlines()[1], {"Other"})
        index = self.dir / "Verify.lean"
        for bad in ("#print axioms Other", "#print axioms ProphetSeparation.Other\n"*2):
            index.write_text(bad)
            with self.assertRaises(SystemExit):
                declarations(index)

    def test_nested_axioms(self):
        index = self.dir / "Nested.lean"
        spaces = ("Nested", "ProphetSeparation")
        index.write_text("#print axioms Nested.limit\n#print axioms ProphetSeparation.exact\n")
        names = qualified(index, spaces)
        self.assertEqual(names, {"Nested.limit", "ProphetSeparation.exact"})
        text = ("'Nested.limit' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                "'ProphetSeparation.exact' does not depend on any axioms")
        with redirect_stdout(StringIO()):
            check_qualified_reports(text, names)
        for bad in (text.replace("propext", "sorryAx"), text.splitlines()[0],
                    text + "\n" + text.splitlines()[1]):
            with self.subTest(bad=bad), self.assertRaises(SystemExit):
                check_qualified_reports(bad, names)
        for bad in ("#print axioms Upstream.limit", "#print axioms Nested.limit\n" * 2, ""):
            index.write_text(bad)
            with self.subTest(bad=bad), self.assertRaises(SystemExit):
                qualified(index, spaces)


if __name__ == "__main__":
    unittest.main()

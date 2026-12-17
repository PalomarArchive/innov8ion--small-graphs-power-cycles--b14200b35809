"""Regression checks for coverage, tree bounds and the explicit witness."""
import json
from pathlib import Path
import unittest

from verify import check


class CertificateTest(unittest.TestCase):
    def setUp(self):
        self.rows = json.loads(Path(__file__).with_name("certificate.json").read_text())
        self.exoo = next(row for row in self.rows if row["exoo"])

    def test_original(self):
        check(self.rows)

    def test_missing_graph(self):
        self.rows[0]["images"].pop()
        self.assertRaises(AssertionError, check, self.rows)

    def test_false_cost_bound(self):
        self.exoo["tree"] = 0
        self.assertRaises(AssertionError, check, self.rows)

    def test_repeated_vertex(self):
        cycle = self.exoo["cycles"][0]
        cycle[1] = cycle[0]
        self.assertRaises(AssertionError, check, self.rows)

    def test_invalid_base_permutation(self):
        self.exoo["exoo"] = [0] * 12
        self.assertRaises(AssertionError, check, self.rows)

    def test_invalid_terminal(self):
        sizes, marks = self.exoo["solutions"][0]
        v = sizes.index(7)
        marks[v] = v
        self.assertRaises(AssertionError, check, self.rows)


if __name__ == "__main__":
    unittest.main()

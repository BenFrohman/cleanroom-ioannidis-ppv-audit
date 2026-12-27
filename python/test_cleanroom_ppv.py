#!/usr/bin/env python3
"""Unit and clean-room replication test suite for python/cleanroom_ppv.py."""

from __future__ import annotations

import unittest
from decimal import Decimal
from fractions import Fraction

from cleanroom_ppv import (
    TABLE4_SCENARIOS,
    critical_R_for_half,
    critical_u_for_half,
    effective_bf_bias,
    fraction_to_decimal,
    goodman_greenland_sensitivity_grid,
    monte_carlo_ppv_bias,
    monte_carlo_ppv_teams,
    ppv_base,
    ppv_bf,
    ppv_bias,
    ppv_teams,
    replicate_table4,
)


class TestCleanroomPPV(unittest.TestCase):
    def test_table4_exact_rationals_and_published_rounding(self) -> None:
        expected_fractions = {
            1: "164/193",
            2: "386/453",
            3: "88/217",
            4: "3/13",
            5: "28/163",
            6: "86/421",
            7: "44/379",
            8: "7/6757",
            9: "3/2003",
        }
        rows = replicate_table4()
        self.assertEqual(len(rows), 9)
        for r in rows:
            self.assertEqual(r["exact_fraction"], expected_fractions[r["row"]])
            self.assertTrue(r["rounded_match"], f"Row {r['row']} failed published rounding match")
            # Rows 1-2 > 0.5; Rows 3-9 < 0.5
            if r["row"] <= 2:
                self.assertTrue(r["gt_half"])
            else:
                self.assertFalse(r["gt_half"])

    def test_decimal_80_matches_exact_fraction(self) -> None:
        for s in TABLE4_SCENARIOS:
            exact = ppv_bias(s.R, s.alpha, 1 - s.power, s.u)
            d80 = fraction_to_decimal(exact, 80)
            reconstructed = d80 * Decimal(exact.denominator)
            err = abs(reconstructed - Decimal(exact.numerator))
            self.assertLess(err, Decimal("1e-70"))

    def test_algebraic_identities(self) -> None:
        R, alpha, beta = Fraction(1, 3), Fraction(5, 100), Fraction(20, 100)
        self.assertEqual(ppv_bias(R, alpha, beta, Fraction(0)), ppv_base(R, alpha, beta))
        self.assertEqual(ppv_bias(R, alpha, beta, Fraction(1)), R / (R + 1))
        self.assertEqual(ppv_teams(R, alpha, beta, 1), ppv_base(R, alpha, beta))
        self.assertEqual(ppv_base(R, alpha, beta), ppv_bf(R, (1 - beta) / alpha))
        u = Fraction(3, 10)
        self.assertEqual(ppv_bias(R, alpha, beta, u), ppv_bf(R, effective_bf_bias(alpha, beta, u)))

    def test_critical_threshold_solvers(self) -> None:
        alpha, beta, u = Fraction(5, 100), Fraction(20, 100), Fraction(3, 10)
        R_star = critical_R_for_half(alpha, beta, u)
        self.assertEqual(ppv_bias(R_star, alpha, beta, u), Fraction(1, 2))
        R_mid = Fraction(1, 4)
        u_star = critical_u_for_half(R_mid, alpha, beta)
        self.assertIsNotNone(u_star)
        assert u_star is not None
        self.assertEqual(ppv_bias(R_mid, alpha, beta, u_star), Fraction(1, 2))

    def test_goodman_greenland_flip_and_bias_cap(self) -> None:
        R, alpha, beta = Fraction(1, 20), Fraction(5, 100), Fraction(20, 100)
        self.assertLess(ppv_base(R, alpha, beta), Fraction(1, 2))
        # Observed Bayes factor BF = 25 > 1/R = 20 flips posterior above 1/2
        self.assertGreater(ppv_bf(R, Fraction(25, 1)), Fraction(1, 2))
        # Effective BF under bias u > 0 is strictly bounded by 1/u
        for u in [Fraction(1, 10), Fraction(3, 10), Fraction(8, 10)]:
            self.assertLess(effective_bf_bias(alpha, beta, u), Fraction(1, 1) / u)

    def test_monte_carlo_convergence_bias_and_teams(self) -> None:
        for s in TABLE4_SCENARIOS[:7]:
            res = monte_carlo_ppv_bias(
                s.R, s.alpha, 1 - s.power, s.u, n_studies=200_000, seed=20261227 + s.row
            )
            self.assertTrue(
                res["within_3sigma"],
                f"Row {s.row} Monte Carlo z={res['z_score']:.3f} exceeded 3 sigma",
            )
        teams_res = monte_carlo_ppv_teams(
            Fraction(1, 5), Fraction(5, 100), Fraction(20, 100), n_teams=5,
            n_studies=200_000, seed=20261327
        )
        self.assertTrue(
            teams_res["within_3sigma"],
            f"n-team Monte Carlo z={teams_res['z_score']:.3f} exceeded 3 sigma",
        )

    def test_goodman_greenland_sensitivity_grid(self) -> None:
        grid = goodman_greenland_sensitivity_grid()
        self.assertEqual(grid["ioannidis_grid_points"], 48)
        self.assertEqual(grid["gg_grid_points"], 48)
        self.assertGreater(grid["binary_to_exact_flips"], 0)
        self.assertGreater(grid["gg_gt_half"], grid["ioannidis_gt_half"])


if __name__ == "__main__":
    unittest.main()

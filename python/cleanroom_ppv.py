#!/usr/bin/env python3
"""Clean-room exact-rational, high-precision decimal, and Monte Carlo replication
of Ioannidis (2005) and Goodman & Greenland (2007) PPV models.

Zero third-party dependencies: uses only Python's standard library
(fractions.Fraction, decimal.Decimal, random.Random, json, csv, argparse).
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import random
from dataclasses import asdict, dataclass
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path
from typing import Any

# 80-digit decimal precision for independent cross-checking against exact rationals.
DECIMAL_PRECISION = 80
getcontext().prec = DECIMAL_PRECISION


@dataclass(frozen=True)
class Table4Scenario:
    row: int
    name: str
    power: Fraction        # 1 - beta
    R: Fraction            # pre-study odds (true / not-true)
    u: Fraction            # bias proportion
    alpha: Fraction        # Type I error rate (0.05 in Table 4)
    published_ppv: str     # published rounded value in Ioannidis (2005) Table 4
    published_decimals: int


TABLE4_SCENARIOS: list[Table4Scenario] = [
    Table4Scenario(1, "Adequately powered RCT with little bias and 1:1 pre-study odds",
                   Fraction(80, 100), Fraction(1, 1), Fraction(10, 100), Fraction(5, 100), "0.85", 2),
    Table4Scenario(2, "Confirmatory meta-analysis of good-quality RCTs",
                   Fraction(95, 100), Fraction(2, 1), Fraction(30, 100), Fraction(5, 100), "0.85", 2),
    Table4Scenario(3, "Meta-analysis of small inconclusive studies",
                   Fraction(80, 100), Fraction(1, 3), Fraction(40, 100), Fraction(5, 100), "0.41", 2),
    Table4Scenario(4, "Underpowered, but well-performed phase I/II RCT",
                   Fraction(20, 100), Fraction(1, 5), Fraction(20, 100), Fraction(5, 100), "0.23", 2),
    Table4Scenario(5, "Underpowered, poorly performed phase I/II RCT",
                   Fraction(20, 100), Fraction(1, 5), Fraction(80, 100), Fraction(5, 100), "0.17", 2),
    Table4Scenario(6, "Adequately powered exploratory epidemiological study",
                   Fraction(80, 100), Fraction(1, 10), Fraction(30, 100), Fraction(5, 100), "0.20", 2),
    Table4Scenario(7, "Underpowered exploratory epidemiological study",
                   Fraction(20, 100), Fraction(1, 10), Fraction(30, 100), Fraction(5, 100), "0.12", 2),
    Table4Scenario(8, "Discovery-oriented exploratory research with massive testing",
                   Fraction(20, 100), Fraction(1, 1000), Fraction(80, 100), Fraction(5, 100), "0.0010", 4),
    Table4Scenario(9, "Discovery-oriented exploratory research with limited bias",
                   Fraction(20, 100), Fraction(1, 1000), Fraction(20, 100), Fraction(5, 100), "0.0015", 4),
]


def fraction_to_decimal(f: Fraction, digits: int = DECIMAL_PRECISION) -> Decimal:
    getcontext().prec = digits
    return Decimal(f.numerator) / Decimal(f.denominator)


def ppv_base(R: Fraction, alpha: Fraction, beta: Fraction) -> Fraction:
    num = (1 - beta) * R
    den = num + alpha
    if den <= 0:
        raise ValueError("Denominator must be strictly positive")
    return num / den


def ppv_bias(R: Fraction, alpha: Fraction, beta: Fraction, u: Fraction) -> Fraction:
    num = (1 - beta) * R + u * beta * R
    den = num + alpha + u * (1 - alpha)
    if den <= 0:
        raise ValueError("Denominator must be strictly positive")
    return num / den


def ppv_teams(R: Fraction, alpha: Fraction, beta: Fraction, n: int) -> Fraction:
    if n < 1:
        raise ValueError("Team count n must be >= 1")
    num = (1 - beta ** n) * R
    den = num + (1 - (1 - alpha) ** n)
    if den <= 0:
        raise ValueError("Denominator must be strictly positive")
    return num / den


def ppv_bf(R: Fraction, bf: Fraction) -> Fraction:
    num = R * bf
    den = num + 1
    if den <= 0:
        raise ValueError("Denominator must be strictly positive")
    return num / den


def effective_bf_bias(alpha: Fraction, beta: Fraction, u: Fraction) -> Fraction:
    return ((1 - beta) + u * beta) / (alpha + u * (1 - alpha))


def critical_R_for_half(alpha: Fraction, beta: Fraction, u: Fraction = Fraction(0)) -> Fraction:
    """Exact pre-study odds R* where PPV_u(R*, alpha, beta, u) == 1/2."""
    num = alpha + u * (1 - alpha)
    den = (1 - beta) + u * beta
    if den <= 0:
        raise ValueError("Effective true-positive rate must be strictly positive")
    return num / den


def critical_u_for_half(R: Fraction, alpha: Fraction, beta: Fraction) -> Fraction | None:
    """Exact bias u* in [0, 1] where PPV_u(R, alpha, beta, u*) == 1/2, or None if no root in [0, 1]."""
    # (1 - beta + u * beta) * R = alpha + u * (1 - alpha)
    # (1 - beta) * R - alpha = u * (1 - alpha - beta * R)
    lhs = (1 - beta) * R - alpha
    coeff = (1 - alpha) - beta * R
    if coeff == 0:
        return None
    u_star = lhs / coeff
    if 0 <= u_star <= 1:
        return u_star
    return None


def replicate_table4() -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    for s in TABLE4_SCENARIOS:
        beta = 1 - s.power
        exact = ppv_bias(s.R, s.alpha, beta, s.u)
        dec80 = fraction_to_decimal(exact, DECIMAL_PRECISION)
        rounded_str = f"{float(exact):.{s.published_decimals}f}"
        eff_bf = effective_bf_bias(s.alpha, beta, s.u)
        bf_flip_threshold = Fraction(1, 1) / s.R
        rows.append({
            "row": s.row,
            "name": s.name,
            "power": str(s.power),
            "R": str(s.R),
            "u": str(s.u),
            "alpha": str(s.alpha),
            "exact_fraction": f"{exact.numerator}/{exact.denominator}",
            "decimal_10": f"{dec80:.10f}",
            "decimal_80": str(dec80),
            "published_ppv": s.published_ppv,
            "rounded_match": rounded_str == s.published_ppv,
            "rounding_delta": f"{float(exact) - float(s.published_ppv):+.6f}",
            "gt_half": exact > Fraction(1, 2),
            "effective_bf": f"{eff_bf.numerator}/{eff_bf.denominator}",
            "bf_flip_threshold": f"{bf_flip_threshold.numerator}/{bf_flip_threshold.denominator}",
        })
    return rows


def monte_carlo_ppv_bias(
    R: Fraction,
    alpha: Fraction,
    beta: Fraction,
    u: Fraction,
    n_studies: int = 200_000,
    seed: int = 20261227,
) -> dict[str, Any]:
    """Clean-room Bernoulli Monte Carlo replication of Ioannidis's bias-u generative process.

    For each simulated study:
    1. Relationship is true with probability R / (R + 1).
    2. If true: significant naturally with prob (1 - beta); otherwise flipped to claimed with prob u.
    3. If false: significant by chance with prob alpha; otherwise flipped to claimed with prob u.
    Empirical PPV = (# claimed and true) / (# claimed).
    """
    rng = random.Random(seed)
    p_true = float(R / (R + 1))
    p_claim_given_true = float((1 - beta) + u * beta)
    p_claim_given_false = float(alpha + u * (1 - alpha))

    claimed_true = 0
    claimed_total = 0
    for _ in range(n_studies):
        is_true = rng.random() < p_true
        if is_true:
            if rng.random() < p_claim_given_true:
                claimed_true += 1
                claimed_total += 1
        else:
            if rng.random() < p_claim_given_false:
                claimed_total += 1

    exact = float(ppv_bias(R, alpha, beta, u))
    empirical = claimed_true / claimed_total if claimed_total > 0 else 0.0
    se = math.sqrt(exact * (1.0 - exact) / claimed_total) if claimed_total > 0 else 0.0
    z_score = (empirical - exact) / se if se > 0 else 0.0
    return {
        "n_studies": n_studies,
        "seed": seed,
        "claimed_true": claimed_true,
        "claimed_total": claimed_total,
        "exact_ppv": exact,
        "empirical_ppv": empirical,
        "binomial_se": se,
        "z_score": z_score,
        "within_3sigma": abs(z_score) <= 3.0,
    }


def monte_carlo_ppv_teams(
    R: Fraction,
    alpha: Fraction,
    beta: Fraction,
    n_teams: int,
    n_studies: int = 200_000,
    seed: int = 20261227,
) -> dict[str, Any]:
    """Clean-room Monte Carlo replication of Ioannidis's n-team competition model."""
    rng = random.Random(seed)
    p_true = float(R / (R + 1))
    p_claim_given_true = float(1 - beta ** n_teams)
    p_claim_given_false = float(1 - (1 - alpha) ** n_teams)

    claimed_true = 0
    claimed_total = 0
    for _ in range(n_studies):
        is_true = rng.random() < p_true
        if is_true:
            if rng.random() < p_claim_given_true:
                claimed_true += 1
                claimed_total += 1
        else:
            if rng.random() < p_claim_given_false:
                claimed_total += 1

    exact = float(ppv_teams(R, alpha, beta, n_teams))
    empirical = claimed_true / claimed_total if claimed_total > 0 else 0.0
    se = math.sqrt(exact * (1.0 - exact) / claimed_total) if claimed_total > 0 else 0.0
    z_score = (empirical - exact) / se if se > 0 else 0.0
    return {
        "n_teams": n_teams,
        "n_studies": n_studies,
        "seed": seed,
        "claimed_true": claimed_true,
        "claimed_total": claimed_total,
        "exact_ppv": exact,
        "empirical_ppv": empirical,
        "binomial_se": se,
        "z_score": z_score,
        "within_3sigma": abs(z_score) <= 3.0,
    }


def goodman_greenland_sensitivity_grid() -> dict[str, Any]:
    """Exact grid sweep over (R, u, BF) comparing Ioannidis binary-threshold PPV_u against
    Goodman & Greenland exact-evidence PPV_BF."""
    R_grid = [Fraction(1, 100), Fraction(1, 20), Fraction(1, 10), Fraction(1, 5),
              Fraction(1, 3), Fraction(1, 2), Fraction(1, 1), Fraction(2, 1)]
    u_grid = [Fraction(0, 10), Fraction(1, 10), Fraction(2, 10), Fraction(3, 10),
              Fraction(5, 10), Fraction(8, 10)]
    bf_grid = [Fraction(3, 1), Fraction(10, 1), Fraction(20, 1), Fraction(50, 1),
               Fraction(100, 1), Fraction(300, 1)]
    alpha = Fraction(5, 100)
    beta = Fraction(20, 100)  # 80% power

    ioannidis_gt_half = 0
    ioannidis_total = 0
    for R in R_grid:
        for u in u_grid:
            ioannidis_total += 1
            if ppv_bias(R, alpha, beta, u) > Fraction(1, 2):
                ioannidis_gt_half += 1

    gg_gt_half = 0
    gg_total = 0
    flips = 0
    for R in R_grid:
        base_lt = ppv_base(R, alpha, beta) < Fraction(1, 2)
        for bf in bf_grid:
            gg_total += 1
            if ppv_bf(R, bf) > Fraction(1, 2):
                gg_gt_half += 1
                if base_lt:
                    flips += 1

    return {
        "alpha": str(alpha),
        "power": str(1 - beta),
        "ioannidis_grid_points": ioannidis_total,
        "ioannidis_gt_half": ioannidis_gt_half,
        "ioannidis_gt_half_fraction": f"{ioannidis_gt_half}/{ioannidis_total}",
        "gg_grid_points": gg_total,
        "gg_gt_half": gg_gt_half,
        "gg_gt_half_fraction": f"{gg_gt_half}/{gg_total}",
        "binary_to_exact_flips": flips,
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Clean-room exact-rational and Monte Carlo audit of Ioannidis (2005) vs. Goodman & Greenland (2007)."
    )
    parser.add_argument("--table4", action="store_true", help="Print exact rational Table 4 replication as JSON")
    parser.add_argument("--monte-carlo", action="store_true", help="Run deterministic Monte Carlo convergence audit")
    parser.add_argument("--n-studies", type=int, default=200_000, help="Number of simulated studies per Monte Carlo run")
    parser.add_argument("--seed", type=int, default=20261227, help="Deterministic PRNG seed")
    parser.add_argument("--sensitivity", action="store_true", help="Run Goodman & Greenland (2007) sensitivity grid")
    parser.add_argument("--csv-out", type=Path, default=None, help="Optional CSV output path for Table 4 replication")
    args = parser.parse_args()

    run_all = not (args.table4 or args.monte_carlo or args.sensitivity)
    report: dict[str, Any] = {}

    if args.table4 or run_all:
        t4 = replicate_table4()
        report["table4"] = t4
        if args.csv_out is not None:
            args.csv_out.parent.mkdir(parents=True, exist_ok=True)
            with args.csv_out.open("w", newline="", encoding="utf-8") as fh:
                writer = csv.DictWriter(fh, fieldnames=list(t4[0].keys()))
                writer.writeheader()
                writer.writerows(t4)

    if args.monte_carlo or run_all:
        mc_rows = []
        # Run Monte Carlo on Table 4 rows 1..7 (rows 8..9 have R=1/1000 so use higher N or test directly)
        for s in TABLE4_SCENARIOS[:7]:
            res = monte_carlo_ppv_bias(
                s.R, s.alpha, 1 - s.power, s.u, n_studies=args.n_studies, seed=args.seed + s.row
            )
            res["row"] = s.row
            mc_rows.append(res)
        mc_teams = monte_carlo_ppv_teams(
            Fraction(1, 5), Fraction(5, 100), Fraction(20, 100), n_teams=5,
            n_studies=args.n_studies, seed=args.seed + 100
        )
        report["monte_carlo_bias"] = mc_rows
        report["monte_carlo_teams"] = mc_teams

    if args.sensitivity or run_all:
        report["goodman_greenland_sensitivity"] = goodman_greenland_sensitivity_grid()

    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

"""Exact rational/integer and analytic property stress checks for the binary
DP-colouring additive gap manuscript.

Covers four independent verification suites (pure Python stdlib, safe under
both `-B -S` and `-B -S -O`, with no `assert` statements):
  1. Exhaustive verification of the 10-edge Bernshteyn-Kostochka k=4 gadget
     on all 2^8 = 256 assignments and single-edge deletion minimality.
  2. Exact Fraction verification of the 3x3 matrix impossibility
     V C V^T + W D W^T = 0 => C = -W D W^T across all 2^3 choices of D in {+-1}^3
     (and all 2^3 column orientations of W), plus exact integer checks of
     prod_i (a_i + 1) <= 3^(k/2) < 2^(k-1) + 1 for even k = 6..40.
  3. Exact verification of the Corollary 8 k=2 distinct-support 2-CNF exact
     value 6: 6-clause witness on 5 variables (unsatisfiable + minimal) AND
     exhaustive proof that no 5-clause distinct-support 2-CNF is unsatisfiable
     (covering all n <= 5 directly plus the exact 4-clause C_4 reduction for n >= 6).
  4. Direct exact/numeric stress checks of Lemma 4 constants (M >= k - 810 D,
     1/4-bit exact probabilities in Fraction, exact binomial Hoeffding tail),
     Lemma 5 Chebyshev inequality (k = 16..4000, three M values each),
     Section 3.1 explicit energy bound (log delta >= -10 s), and Section 3.4
     error recursion (C_1 = 75 beats e^(-100 s) for all s >= 1).
"""
from fractions import Fraction
from itertools import combinations, product
import math


def _require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


# ---------------------------------------------------------------------------
# 1. Exhaustive verification of the 10-edge BK k=4 gadget
# ---------------------------------------------------------------------------

def bk_ten_edge_gadget():
    """Return the 10 distinct 4-edges and forbidden words on 8 vertices (0..7)."""
    edges = []
    for copy_idx in (0, 1):
        a, b, c = 3 * copy_idx, 3 * copy_idx + 1, 3 * copy_idx + 2
        y, z = 6, 7
        for u, v in ((a, b), (b, c), (c, a)):
            edges.append(((u, v, y, z), (0, 1, 0, copy_idx)))
        edges.append(((a, b, c, y), (0, 0, 0, 0)))
        edges.append(((a, b, c, z), (1, 1, 1, copy_idx)))
    return edges


def _uncovered_count(n, edges, antipodal=True):
    uncovered = 0
    k = len(edges[0][0])
    for x in range(1 << n):
        hit = False
        for pos, bits in edges:
            diff = sum(((x >> p) & 1) ^ b for p, b in zip(pos, bits))
            if diff == 0 or (antipodal and diff == k):
                hit = True
                break
        if not hit:
            uncovered += 1
    return uncovered


def check_bk_gadget():
    edges = bk_ten_edge_gadget()
    _require(len(edges) == 10, "Expected 10 edges")
    supports = {frozenset(pos) for pos, _ in edges}
    _require(len(supports) == 10, "Edges must have pairwise distinct supports")
    _require(all(len(s) == 4 for s in supports), "All edges must be 4-uniform")

    uncovered_full = _uncovered_count(8, edges, antipodal=True)
    _require(uncovered_full == 0, f"10-edge gadget left {uncovered_full} uncovered")

    del_counts = []
    for idx in range(10):
        reduced = edges[:idx] + edges[idx + 1:]
        u = _uncovered_count(8, reduced, antipodal=True)
        _require(u in (14, 28), f"Deleting edge {idx} uncovered {u}, expected 14 or 28")
        del_counts.append(u)

    n14 = del_counts.count(14)
    n28 = del_counts.count(28)
    _require(n14 == 4 and n28 == 6, f"Unexpected deletion distribution: {del_counts}")
    return (
        f"[1. BK 10-edge k=4 gadget] PASS: 0/256 uncovered; "
        f"deleting any single edge uncovers 14 ({n14} edges) or 28 ({n28} edges) assignments."
    )


# ---------------------------------------------------------------------------
# 2. Exact 3x3 matrix impossibility & even-k partition bound
# ---------------------------------------------------------------------------

def _mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][r] * B[r][j] for r in range(n)) for j in range(n)] for i in range(n)]


def _mat_transpose(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def _even_partitions(k, min_part=2):
    if k == 0:
        yield ()
        return
    for p in range(min_part, k + 1, 2):
        for rest in _even_partitions(k - p, p):
            yield (p,) + rest


def check_matrix_and_partitions():
    V = [
        [Fraction(0), Fraction(1), Fraction(1)],
        [Fraction(1), Fraction(0), Fraction(1)],
        [Fraction(1), Fraction(1), Fraction(0)],
    ]
    V_inv = [
        [Fraction(-1, 2), Fraction(1, 2), Fraction(1, 2)],
        [Fraction(1, 2), Fraction(-1, 2), Fraction(1, 2)],
        [Fraction(1, 2), Fraction(1, 2), Fraction(-1, 2)],
    ]
    I3 = [[Fraction(int(i == j)) for j in range(3)] for i in range(3)]
    _require(_mat_mul(V, V_inv) == I3 and _mat_mul(V_inv, V) == I3, "V_inv mismatch")

    # Base oriented W: column j omits row j and puts (+1, -1) on the other two rows.
    W_base = [
        [Fraction(0), Fraction(1), Fraction(-1)],
        [Fraction(-1), Fraction(0), Fraction(1)],
        [Fraction(1), Fraction(-1), Fraction(0)],
    ]

    # Check across all 2^3 column orientations of W and all 2^3 diagonal signs D in {+-1}^3
    checked_pairs = 0
    for ori in product((-1, 1), repeat=3):
        W = [[W_base[i][j] * ori[j] for j in range(3)] for i in range(3)]
        neg_W = [[-W[i][j] for j in range(3)] for i in range(3)]
        _require(_mat_mul(V, W) == neg_W, "VW != -W")
        _require(_mat_mul(V_inv, W) == neg_W, "V^{-1}W != -W")
        Wt = _mat_transpose(W)

        for d_vec in product((-1, 1), repeat=3):
            D = [[Fraction(d_vec[i] if i == j else 0) for j in range(3)] for i in range(3)]
            WDWt = _mat_mul(_mat_mul(W, D), Wt)
            C = [[-WDWt[i][j] for j in range(3)] for i in range(3)]

            # Verify V C V^T + W D W^T == 0 identically
            lhs = _mat_mul(_mat_mul(V, C), _mat_transpose(V))
            zero_check = [[lhs[i][j] + WDWt[i][j] for j in range(3)] for i in range(3)]
            _require(all(zero_check[i][j] == 0 for i in range(3) for j in range(3)),
                     "Identity V C V^T + W D W^T = 0 failed")

            # Check diagonal entries of C are -(d_2+d_3), -(d_1+d_3), -(d_1+d_2)
            diag_C = (C[0][0], C[1][1], C[2][2])
            expected_diag = (
                Fraction(-(d_vec[1] + d_vec[2])),
                Fraction(-(d_vec[0] + d_vec[2])),
                Fraction(-(d_vec[0] + d_vec[1])),
            )
            _require(diag_C == expected_diag, f"Unexpected diag(C): {diag_C}")
            _require(any(entry != 0 for entry in diag_C), f"Zero diagonal for D={d_vec}")
            _require(max(abs(entry) for entry in diag_C) == 2,
                     f"Expected max |diag(C)| == 2 for D={d_vec}")
            checked_pairs += 1

    # Check 2j + 1 <= 3^j for j = 1..20
    for j in range(1, 21):
        _require(2 * j + 1 <= 3 ** j, f"2j+1 <= 3^j failed at j={j}")

    # Check 3^(k/2) < 2^(k-1) + 1 for even k = 6, 8, ..., 40
    for k in range(6, 42, 2):
        _require(3 ** (k // 2) < (1 << (k - 1)) + 1, f"3^(k/2) bound failed at k={k}")

    # Exhaustive even-part partitions for k = 4 (uniqueness of (2,2)) and k = 6..24
    parts4 = list(_even_partitions(4))
    top4 = [p for p in parts4 if math.prod(a + 1 for a in p) >= 9]
    _require(top4 == [(2, 2)], f"Expected unique k=4 partition (2,2), got {top4}")

    total_parts = 0
    for k in range(6, 26, 2):
        limit = (1 << (k - 1)) + 1
        cap = 3 ** (k // 2)
        for part in _even_partitions(k):
            prod_val = math.prod(a + 1 for a in part)
            _require(prod_val <= cap < limit, f"Partition {part} failed bound at k={k}")
            total_parts += 1

    return (
        f"[2. 3x3 matrix impossibility & even-k partitions] PASS: "
        f"{checked_pairs} exact Fraction (W, D) checks (all 8 signs x 8 orientations, diag(C) != 0); "
        f"3^(k/2) < 2^(k-1)+1 for all even k=6..40; {total_parts} even partitions checked for k=6..24; "
        f"unique k=4 top partition (2,2)."
    )


# ---------------------------------------------------------------------------
# 3. Exact verification of k=2 distinct-support 2-CNF minimum = 6
# ---------------------------------------------------------------------------

def _has_unsat_distinct_2cnf(n, m):
    """Exhaustively check whether ANY m-clause distinct-support 2-CNF on n
    variables is unsatisfiable, using exact 2^n-bit coverage masks."""
    all_ones = (1 << (1 << n)) - 1
    pairs = list(combinations(range(n), 2))
    # Precompute the 4 clause-falsification bitmasks for every variable pair
    pair_masks = {}
    for a, b in pairs:
        masks = []
        for fa in (0, 1):
            for fb in (0, 1):
                bitmask = 0
                for x in range(1 << n):
                    if ((x >> a) & 1) == fa and ((x >> b) & 1) == fb:
                        bitmask |= 1 << x
                masks.append(bitmask)
        pair_masks[(a, b)] = tuple(masks)

    checked_graphs = 0
    checked_instances = 0
    for edge_set in combinations(pairs, m):
        checked_graphs += 1
        # Necessary condition for a full cover: every assignment must be coverable
        # by at least one polarity choice (always true for m>=1), and we test all 4^m choices
        ms = [pair_masks[e] for e in edge_set]
        # Fast exact recursive check with exact upper-bound union pruning
        # Since every clause covers exactly 2^(n-2) assignments, if remaining
        # clauses cannot possibly cover the uncovered bits (popcount check), prune!
        per_clause = 1 << (n - 2)
        total_bits = 1 << n

        def dfs(idx, covered):
            if idx == m:
                return covered == all_ones
            rem = m - idx
            if covered.bit_count() + rem * per_clause < total_bits:
                return False
            for cm in ms[idx]:
                if dfs(idx + 1, covered | cm):
                    return True
            return False

        checked_instances += 4 ** m
        if dfs(0, 0):
            return True, checked_graphs, checked_instances
    return False, checked_graphs, checked_instances


def check_k2_distinct_2cnf():
    # Explicit 6-clause witness on 5 variables (matches Corollary 8 & dp_a.py)
    clauses = [
        ((0, 1), (1, 0)),
        ((1, 2), (1, 0)),
        ((2, 0), (1, 1)),
        ((0, 3), (0, 0)),
        ((3, 4), (1, 0)),
        ((4, 0), (1, 0)),
    ]
    _require(len(clauses) == 6, "Expected 6 clauses")
    supports = {frozenset(pos) for pos, _ in clauses}
    _require(len(supports) == 6 and all(len(s) == 2 for s in supports),
             "Clauses must have 6 pairwise distinct 2-variable supports")

    sat_full = _uncovered_count(5, clauses, antipodal=False)
    _require(sat_full == 0, f"6-clause witness had {sat_full} satisfying assignments")

    del_sat_counts = []
    for idx in range(6):
        reduced = clauses[:idx] + clauses[idx + 1:]
        s_cnt = _uncovered_count(5, reduced, antipodal=False)
        _require(s_cnt > 0, f"Deleting clause {idx} left instance unsatisfiable")
        del_sat_counts.append(s_cnt)

    # Exhaustively verify no 4-clause distinct-support 2-CNF on 4 variables is UNSAT
    # (needed for the min-degree >= 2 reduction from n >= 6 to n <= 5!)
    unsat4_4, g4_4, inst4_4 = _has_unsat_distinct_2cnf(4, 4)
    _require(not unsat4_4, "Found unexpected 4-clause UNSAT 2-CNF on 4 variables")

    # Exhaustively verify no 5-clause distinct-support 2-CNF on n=4 or n=5 variables is UNSAT
    unsat5_4, g5_4, inst5_4 = _has_unsat_distinct_2cnf(4, 5)
    _require(not unsat5_4, "Found unexpected 5-clause UNSAT 2-CNF on 4 variables")

    unsat5_5, g5_5, inst5_5 = _has_unsat_distinct_2cnf(5, 5)
    _require(not unsat5_5, "Found unexpected 5-clause UNSAT 2-CNF on 5 variables")

    return (
        f"[3. Corollary 8 k=2 exact value 6] PASS: 6-clause witness on 5 vars has 0/32 sat "
        f"(deleting any 1 clause yields {del_sat_counts} sat); "
        f"exhaustive nonexistence of 5-clause UNSAT on n<=5 verified "
        f"(n=4: {g5_4} graphs/{inst5_4} instances; n=5: {g5_5} graphs/{inst5_5} instances; "
        f"plus 4-clause n=4 reduction: {g4_4} graphs/{inst4_4} instances -> holds for all n)."
    )


# ---------------------------------------------------------------------------
# 4. Analytic & exact constant stress checks (Lemma 4, Lemma 5, §3.1, §3.4)
# ---------------------------------------------------------------------------

def check_lemma4_constants():
    # 4a. Exact M >= k - 810 D vs 1300 D for D = 1..1000
    max_ratio = 0.0
    for D in range(1, 1001):
        loss = 3.0 * 192.0 * (D + 1) * math.log(2.0) + 11.0 * D
        ratio = loss / D
        max_ratio = max(max_ratio, ratio)
        _require(loss <= 810.0 * D < 1300.0 * D, f"Lemma 4 constant failed at D={D}: {loss}")

    # 4b. Exact 1/4-bit probability test in Fraction for weights w = 1..12 and b in {0,1}
    p = Fraction(1, 4)
    q = Fraction(3, 4)
    for w in range(1, 13):
        for b in (0, 1):
            prob_one = Fraction(0)
            for ones in range(w + 1):
                if (ones + b) % 2 == 1:
                    prob_one += math.comb(w, ones) * (p ** ones) * (q ** (w - ones))
            exact_formula = (Fraction(1) - ((-1) ** b) * Fraction(1, 2 ** w)) / 2
            lower_formula = (Fraction(1) - Fraction(1, 2 ** w)) / 2
            _require(prob_one == exact_formula, f"1/4-bit formula mismatch w={w}, b={b}")
            _require(prob_one >= lower_formula, f"1/4-bit lower bound mismatch w={w}, b={b}")
            if w == 1:
                _require(prob_one >= Fraction(1, 4), "w=1 lower bound failed")
            else:
                _require(prob_one >= Fraction(3, 8), "w>=2 lower bound failed")

    # 4c. Exact binomial Hoeffding tail for l = 1..40 and cosh(lam/2) <= exp(lam^2/8)
    for step in range(1, 801):
        lam = step / 100.0
        _require(math.cosh(lam / 2.0) <= math.exp(lam * lam / 8.0) * (1.0 + 1e-15),
                 f"cosh bound failed at lam={lam}")

    tail_checks = 0
    for l in range(1, 41):
        denom = 1 << l
        mean = l / 2.0
        for thr in range(l // 2 + 1, l + 1):
            u = thr - mean
            if u <= 0:
                continue
            prob = sum(math.comb(l, k) for k in range(thr, l + 1)) / denom
            bound = math.exp(-2.0 * u * u / l)
            _require(prob <= bound * (1.0 + 1e-12),
                     f"Binomial tail failed at l={l}, thr={thr}: {prob} > {bound}")
            tail_checks += 1

    return (
        f"[4a. Lemma 4 constants] PASS: max loss/D = {max_ratio:.2f} <= 810 < 1300 (D=1..1000); "
        f"24 exact Fraction 1/4-bit checks; {tail_checks} exact binomial Hoeffding tail checks."
    )


def check_lemma5_chebyshev():
    checked = 0
    min_ratio = float("inf")
    for k in range(16, 4001):
        m_lo = (3 * k + 3) // 4
        m_mid = (7 * k) // 8
        m_hi = k
        for M in (m_lo, m_mid, m_hi):
            _require(4 * M >= 3 * k and M <= k and M >= 12, f"Bad M={M} at k={k}")
            d = M - (k // 2) - 1
            _require(8 * d >= k, f"d >= k/8 failed at k={k}, M={M}, d={d}")

            x = (M + 1) / (M - 1)
            lhs_cosh = math.cosh(1.0 / math.sqrt(M))
            mid_bound = 1.0 + 1.0 / M
            _require(lhs_cosh <= mid_bound <= x, f"cosh chain failed at M={M}")

            # T_d(x) = cosh(d * acosh(x)); work in log space to avoid overflow at k=4000
            ac = math.acosh(x)
            _require(ac >= 1.0 / math.sqrt(M), f"acosh lower bound failed at M={M}")
            # log(T_d(x)) = d*ac + log(1 + exp(-2*d*ac)) - log(2)
            log_td = d * ac + math.log1p(math.exp(-2.0 * d * ac)) - math.log(2.0)
            target_log = math.sqrt(k) / 8.0 - math.log(2.0)
            _require(log_td >= target_log, f"Chebyshev log bound failed at k={k}, M={M}")
            min_ratio = min(min_ratio, log_td - target_log)

            # For k <= 120, also cross-check exact rational recurrence T_d(x) against cosh(d*acosh(x))
            if k <= 120 and M == m_lo:
                xf = Fraction(M + 1, M - 1)
                a_t, b_t = Fraction(1), xf
                for _ in range(d - 1):
                    a_t, b_t = b_t, 2 * xf * b_t - a_t
                log_exact = math.log(b_t.numerator) - math.log(b_t.denominator)
                _require(abs(log_exact - log_td) < 1e-10,
                         f"Exact recurrence vs cosh mismatch at k={k}, M={M}")
            checked += 1

    return (
        f"[4b. Lemma 5 Chebyshev] PASS: {checked} (k, M) triples across k=16..4000 "
        f"(min log-margin above sqrt(k)/8 - log 2 = {min_ratio:.4f}; exact Fraction recurrence matched for k<=120)."
    )


def check_sec3_constants():
    # Section 3.1: 8s(1 - tau) <= s*e^(1/2) + e^(8s)*(s*delta + tau), tau = e^(-100s)
    # Rearranging in log space (avoids IEEE-754 underflow for large s):
    #   delta >= e^(-8s) * (8*(1 - e^(-100s)) - e^(1/2) - e^(-92s)/s)
    #   log(delta) + 10s >= 2s + log(8*(1 - e^(-100s)) - e^(1/2) - e^(-92s)/s)
    min_energy_margin = float("inf")
    sqrt_e = math.exp(0.5)
    for s in range(1, 501):
        tau = math.exp(-100.0 * s) if s <= 7 else 0.0
        corr = (math.exp(-92.0 * s) / s) if s <= 7 else 0.0
        # For s >= 8, 8*tau + e^(-92s)/s < 1e-300, strictly bounded by 1e-100 below
        bracket = 8.0 * (1.0 - tau) - sqrt_e - corr - (1e-100 if s >= 8 else 0.0)
        _require(bracket > 0.0, f"Nonpositive Section 3.1 bracket at s={s}")
        margin = 2.0 * s + math.log(bracket)
        min_energy_margin = min(min_energy_margin, margin)
        _require(margin >= 3.84, f"Section 3.1 margin {margin} < 3.84 at s={s}")

    # Section 3.4: tau_{j+1} = 2*tau_j + (2s+2)*4^{-p}, p = C_1 * s, compare tau_{2s} vs e^{-100s}
    # First confirm C_1 = 74 fails the stated bound 2^(2s)*(2s+2)*4^(-C_1*s) <= e^(-100s) at s = 1
    # (exact threshold at s=1 is 2 + 100/ln(4) ~= 74.1348)
    log_tau_74_s1 = 2.0 * math.log(2.0) + math.log(4.0) - 74.0 * math.log(4.0)
    _require(log_tau_74_s1 > -100.0, "Expected C_1=74 to fail stated upper bound at s=1")

    min_rec_margin = float("inf")
    for s in range(1, 501):
        p = 75 * s
        # Exact closed form for r = 2s steps: tau_{2s} = (2^(2s) - 1)*(2s + 2)*4^(-p) < 2^(2s)*(2s+2)*4^(-75s)
        log_upper = (2 * s) * math.log(2.0) + math.log(2 * s + 2) - p * math.log(4.0)
        target = -100.0 * s
        margin = target - log_upper
        min_rec_margin = min(min_rec_margin, margin)
        _require(margin > 0.0, f"Section 3.4 error recursion failed at s={s} for C_1=75")

    # Also verify exact algebraic recurrence matches closed form for s=1..5 in Fraction
    for s in range(1, 6):
        step_err = Fraction(2 * s + 2, 4 ** (75 * s))
        tau_f = Fraction(0)
        for _ in range(2 * s):
            tau_f = 2 * tau_f + step_err
        closed = ((1 << (2 * s)) - 1) * step_err
        _require(tau_f == closed, f"Recursion closed form mismatch at s={s}")

    return (
        f"[4c. Section 3.1 & 3.4 constants] PASS: Section 3.1 log(delta)+10s >= {min_energy_margin:.4f} >= 3.84 (s=1..500); "
        f"Section 3.4 C_1=75 error recursion beats e^(-100s) for all s=1..500 "
        f"(min log-margin = {min_rec_margin:.4f}; C_1=74 confirmed insufficient at s=1)."
    )


def run():
    outputs = [
        check_bk_gadget(),
        check_matrix_and_partitions(),
        check_k2_distinct_2cnf(),
        check_lemma4_constants(),
        check_lemma5_chebyshev(),
        check_sec3_constants(),
    ]
    return "\n".join(outputs)


if __name__ == "__main__":
    print(run())

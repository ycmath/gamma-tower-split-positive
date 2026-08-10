#!/usr/bin/env python3
"""
replay_eta_class.py -- independent replay of the class eta in H^2(V4; K_1).

Setting
-------
  V4 = {1, P, s, sP}, elementary abelian of order 4 (s is the involution
  usually written sigma).  Elements are encoded as bit pairs (p, sigma):

      1 = (0,0)     P = (1,0)     s = (0,1)     sP = (1,1)

  Coefficient family:  K_m = (Z/2^m)^2 with ordered basis

      e_soc  = (1,0)   "socle-vector"
      e_head = (0,1)   "head-vector"

  Action (the P-only convention used throughout this script):

      P and sP act by   M = [[1, 1], [0, -1]]  mod 2^m,
      1 and s  act by   the identity.

  Equivalently, g acts by M exactly when the action character chi(g) = x_P(g)
  is 1, where x_P, x_s are the degree-one characters dual to P and s.  At m = 1
  the matrix M reduces to the unipotent P_1 = [[1,1],[0,1]] over F2, and the
  socle-vector e_soc is fixed by the whole group.

  Degree-one generator (all m >= 1):

      f(1) = 0,  f(P) = 0,  f(s) = f(sP) = (2^(m-1), 0) = 2^(m-1) * e_soc.

What is verified
----------------
  (a) dim Z^2, dim B^2, dim H^2 of V4 with coefficients K_1, using the FULL
      inhomogeneous bar complex.  COCHAINS ARE NOT NORMALIZED: C^n is the space
      of all maps V4^n -> K_1, so dim C^1 = 8, dim C^2 = 32, dim C^3 = 128 over
      F2.  The normalized subcomplex (dim C^1 = 6, C^2 = 18, C^3 = 54) is
      computed as well and the two rank conventions are reconciled.
  (b) The explicit connecting-map cocycle: lift the degree-one generator of
      K_m to K_{m+1} by the same formula, take its coboundary, and divide by
      2^m.  This is checked for m = 1..6 and yields the same K_1-valued
      2-cocycle every time.
  (c) That cocycle is a 2-cocycle and is not a 2-coboundary, so it generates
      H^2(V4;K_1) = C2; hence eta != 0.
  (d) Convention analysis of the three quadratic monomials in x_P, x_s, of the
      all-ones representative, and of the diagonal square, in this convention
      and in the diagonal-extension convention.

Exact arithmetic only (Python integers and F2 linear algebra).  Standard
library only.  ASCII output.  Exit status 0 iff every check passes.
"""

from itertools import product

# ----------------------------------------------------------------------
# group V4
# ----------------------------------------------------------------------
E_ELT = (0, 0)
P_ELT = (1, 0)
S_ELT = (0, 1)
SP_ELT = (1, 1)
GROUP = [E_ELT, P_ELT, S_ELT, SP_ELT]
NONID = [P_ELT, S_ELT, SP_ELT]
LABEL = {E_ELT: "1", P_ELT: "P", S_ELT: "s", SP_ELT: "sP"}

# action characters, written as coefficients of (x_P, x_s)
CHI_P_ONLY = (1, 0)   # P and sP act by M; 1 and s act trivially
CHI_DIAGONAL = (1, 1)  # P and s act by M; 1 and sP act trivially


def gmul(g, h):
    return (g[0] ^ h[0], g[1] ^ h[1])


def chi_value(g, chi):
    return ((g[0] & chi[0]) ^ (g[1] & chi[1])) & 1


def act(g, v, mod, chi):
    """Apply M = [[1,1],[0,-1]] mod `mod` when chi(g) = 1, else the identity."""
    x, y = v
    if chi_value(g, chi):
        return ((x + y) % mod, (-y) % mod)
    return (x % mod, y % mod)


def vadd(u, v, mod):
    return ((u[0] + v[0]) % mod, (u[1] + v[1]) % mod)


def vsub(u, v, mod):
    return ((u[0] - v[0]) % mod, (u[1] - v[1]) % mod)


# ----------------------------------------------------------------------
# exact F2 linear algebra on bitmask vectors
# ----------------------------------------------------------------------
def f2_basis(vectors):
    """Reduced xor-basis of the span of `vectors` (list of int bitmasks)."""
    basis = []
    for v in vectors:
        x = v
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return basis


def f2_rank(vectors):
    return len(f2_basis(vectors))


def f2_in_span(vec, basis):
    x = vec
    for b in basis:
        if (x ^ b) < x:
            x ^= b
    return x == 0


def f2_dot(u, v):
    return bin(u & v).count("1") & 1


# ----------------------------------------------------------------------
# inhomogeneous bar cochain complex with coefficients in K_1 = F2^2
# ----------------------------------------------------------------------
def tuple_index(n, elts):
    tuples = list(product(elts, repeat=n))
    return tuples, {t: i for i, t in enumerate(tuples)}


def cochain_dim(n, elts):
    return 2 * (len(elts) ** n)


def d_columns(n, elts, chi):
    """Columns of d^n : C^n -> C^(n+1) as F2 bitmasks.

    Bit 2*i + c of an output vector is coordinate c of the value at the i-th
    (n+1)-tuple.  `elts` = GROUP gives the full (unnormalized) complex;
    `elts` = NONID gives the normalized subcomplex, because a cochain then has
    no basis key containing the identity and therefore vanishes there.
    """
    out_tuples, out_index = tuple_index(n + 1, elts)
    in_tuples, _ = tuple_index(n, elts)
    cols = []
    for t0 in in_tuples:
        for c in (0, 1):
            bv = (1, 0) if c == 0 else (0, 1)
            f = {t0: bv}
            word = 0
            for ot in out_tuples:
                # d f (g_0,...,g_n) = g_0.f(g_1..g_n) + sum_i f(..g_i g_{i+1}..)
                #                     + f(g_0..g_{n-1})     (characteristic 2)
                acc = act(ot[0], f.get(ot[1:], (0, 0)), 2, chi)
                for i in range(n):
                    merged = ot[:i] + (gmul(ot[i], ot[i + 1]),) + ot[i + 2:]
                    acc = ((acc[0] ^ f.get(merged, (0, 0))[0]),
                           (acc[1] ^ f.get(merged, (0, 0))[1]))
                tail = f.get(ot[:-1], (0, 0))
                acc = (acc[0] ^ tail[0], acc[1] ^ tail[1])
                oi = out_index[ot]
                if acc[0] & 1:
                    word |= 1 << (2 * oi)
                if acc[1] & 1:
                    word |= 1 << (2 * oi + 1)
            cols.append(word)
    return cols


def c2_to_int(vals, elts):
    """Encode a dict {(g,h): (a,b)} as an F2 bitmask of C^2 over `elts`."""
    _, index = tuple_index(2, elts)
    word = 0
    for t, v in vals.items():
        if t not in index:
            if v != (0, 0):
                raise ValueError("value outside the chosen cochain space")
            continue
        i = index[t]
        if v[0] & 1:
            word |= 1 << (2 * i)
        if v[1] & 1:
            word |= 1 << (2 * i + 1)
    return word


def apply_columns(cols, vec):
    out = 0
    i = 0
    while vec:
        if vec & 1:
            out ^= cols[i]
        vec >>= 1
        i += 1
    return out


class Complex(object):
    """Bundles the differentials and the derived dimensions for one setting."""

    def __init__(self, elts, chi, name):
        self.elts = elts
        self.chi = chi
        self.name = name
        self.d0 = d_columns(0, elts, chi)
        self.d1 = d_columns(1, elts, chi)
        self.d2 = d_columns(2, elts, chi)
        self.dim_c0 = cochain_dim(0, elts)
        self.dim_c1 = cochain_dim(1, elts)
        self.dim_c2 = cochain_dim(2, elts)
        self.dim_c3 = cochain_dim(3, elts)
        self.rank_d0 = f2_rank(self.d0)
        self.rank_d1 = f2_rank(self.d1)
        self.rank_d2 = f2_rank(self.d2)
        self.b1_basis = f2_basis(self.d0)
        self.b2_basis = f2_basis(self.d1)
        self.dim_z1 = self.dim_c1 - self.rank_d1
        self.dim_b1 = self.rank_d0
        self.dim_h1 = self.dim_z1 - self.dim_b1
        self.dim_z2 = self.dim_c2 - self.rank_d2
        self.dim_b2 = self.rank_d1
        self.dim_h2 = self.dim_z2 - self.dim_b2

    def is_cocycle(self, vec):
        return apply_columns(self.d2, vec) == 0

    def is_coboundary(self, vec):
        return f2_in_span(vec, self.b2_basis)


# ----------------------------------------------------------------------
# the connecting-map cocycle
# ----------------------------------------------------------------------
def connecting_cocycle(m, chi):
    """Lift the degree-one generator of K_m to K_{m+1}, take d, divide by 2^m.

    Returns (divisible, raw_table_mod_2^(m+1), reduced_table_in_K_1).
    """
    mod = 2 ** (m + 1)
    half = 2 ** (m - 1)
    div = 2 ** m

    def lift(g):
        return (half, 0) if g[1] else (0, 0)

    raw = {}
    for g in GROUP:
        for h in GROUP:
            val = vsub(vadd(act(g, lift(h), mod, chi), lift(g), mod),
                       lift(gmul(g, h)), mod)
            raw[(g, h)] = val
    divisible = all(v[0] % div == 0 and v[1] % div == 0 for v in raw.values())
    reduced = {}
    for t, v in raw.items():
        reduced[t] = ((v[0] // div) % 2, (v[1] // div) % 2)
    return divisible, raw, reduced


def expected_eta_table():
    """Value e_soc = (1,0) exactly on the four pairs (g,h) with g,h in {s,sP}."""
    tab = {}
    for g in GROUP:
        for h in GROUP:
            tab[(g, h)] = (1, 0) if (g[1] and h[1]) else (0, 0)
    return tab


# ----------------------------------------------------------------------
# cup products of degree-one characters, embedded through the socle
# ----------------------------------------------------------------------
def x_P(g):
    return g[0]


def x_s(g):
    return g[1]


def cup_socle(a, b):
    """(g,h) -> (a(g)*b(h)) * e_soc, an F2-valued cup product pushed into K_1."""
    vals = {}
    for g in GROUP:
        for h in GROUP:
            vals[(g, h)] = (1, 0) if (a(g) & b(h)) else (0, 0)
    return vals


def xor_tables(*tabs):
    out = {}
    for g in GROUP:
        for h in GROUP:
            a = 0
            b = 0
            for t in tabs:
                v = t[(g, h)]
                a ^= v[0] & 1
                b ^= v[1] & 1
            out[(g, h)] = (a, b)
    return out


# ----------------------------------------------------------------------
# reporting helpers
# ----------------------------------------------------------------------
RESULTS = []


def check(name, ok):
    RESULTS.append(bool(ok))
    print("[%s] %s" % ("PASS" if ok else "FAIL", name))
    return bool(ok)


def rule(title):
    print("")
    print("-" * 72)
    print(title)
    print("-" * 72)


def print_table(tab):
    print("      g \\ h   " + "".join("%6s" % LABEL[h] for h in GROUP))
    for g in GROUP:
        cells = []
        for h in GROUP:
            v = tab[(g, h)]
            cells.append("%6s" % ("(%d,%d)" % (v[0], v[1])))
        print("      %-8s" % LABEL[g] + "".join(cells))


# ----------------------------------------------------------------------
def main():
    print("=" * 72)
    print("replay_eta_class.py -- the class eta in H^2(V4; K_1)")
    print("=" * 72)
    print("group        V4 = {1, P, s, sP}")
    print("module       K_m = (Z/2^m)^2, basis (socle-vector, head-vector)")
    print("action       P and sP act by M = [[1,1],[0,-1]] mod 2^m")
    print("             1 and s act trivially   (action character chi = x_P)")
    print("generator    f(P) = 0,  f(s) = f(sP) = (2^(m-1), 0)")
    print("arithmetic   exact integers and exact F2 linear algebra")

    # ------------------------------------------------------------------
    # (a) dimensions of Z^2, B^2, H^2 over K_1
    # ------------------------------------------------------------------
    rule("(a) H^2(V4; K_1): full inhomogeneous bar complex")
    print("COCHAINS ARE NOT NORMALIZED: C^n = all maps V4^n -> K_1.")
    full = Complex(GROUP, CHI_P_ONLY, "unnormalized")
    print("")
    print("  dim C^0 (over F2)          = %d" % full.dim_c0)
    print("  dim C^1 (over F2)          = %d" % full.dim_c1)
    print("  dim C^2 (over F2)          = %d" % full.dim_c2)
    print("  dim C^3 (over F2)          = %d" % full.dim_c3)
    print("  rank d^0                   = %d" % full.rank_d0)
    print("  rank d^1                   = %d" % full.rank_d1)
    print("  rank d^2                   = %d" % full.rank_d2)
    print("  dim Z^1 = dim C^1 - rank d^1 = %d" % full.dim_z1)
    print("  dim B^1 = rank d^0           = %d" % full.dim_b1)
    print("  dim H^1                      = %d" % full.dim_h1)
    print("  dim Z^2 = dim C^2 - rank d^2 = %d" % full.dim_z2)
    print("  dim B^2 = rank d^1           = %d" % full.dim_b2)
    print("  dim H^2                      = %d" % full.dim_h2)
    print("")
    check("unnormalized dim C^1 = 8, C^2 = 32, C^3 = 128",
          (full.dim_c1, full.dim_c2, full.dim_c3) == (8, 32, 128))
    check("unnormalized rank d^0 = 1", full.rank_d0 == 1)
    check("unnormalized rank d^1 = 6", full.rank_d1 == 6)
    check("unnormalized rank d^2 = 25", full.rank_d2 == 25)
    check("unnormalized dim Z^2 = 7", full.dim_z2 == 7)
    check("unnormalized dim B^2 = 6", full.dim_b2 == 6)
    check("dim H^2(V4; K_1) = 1  (so H^2 = C2)", full.dim_h2 == 1)
    check("dim H^1(V4; K_1) = 1  (so H^1 = C2)", full.dim_h1 == 1)
    check("d^1 o d^0 = 0", all(apply_columns(full.d1, c) == 0 for c in full.d0))
    check("d^2 o d^1 = 0", all(apply_columns(full.d2, c) == 0 for c in full.d1))

    rule("(a') reconciliation: normalized subcomplex vs full complex")
    norm = Complex(NONID, CHI_P_ONLY, "normalized")
    print("  quantity                unnormalized   normalized   difference")
    rows = [
        ("dim C^1", full.dim_c1, norm.dim_c1),
        ("dim C^2", full.dim_c2, norm.dim_c2),
        ("dim C^3", full.dim_c3, norm.dim_c3),
        ("rank d^0", full.rank_d0, norm.rank_d0),
        ("rank d^1", full.rank_d1, norm.rank_d1),
        ("rank d^2", full.rank_d2, norm.rank_d2),
        ("dim Z^2", full.dim_z2, norm.dim_z2),
        ("dim B^2", full.dim_b2, norm.dim_b2),
        ("dim H^2", full.dim_h2, norm.dim_h2),
        ("dim H^1", full.dim_h1, norm.dim_h1),
    ]
    for name, a, b in rows:
        print("  %-22s %8d %12d %12d" % (name, a, b, a - b))
    print("")
    print("  A cochain space splits as normalized part + degenerate part.")
    print("  The degenerate subcomplex is acyclic, so it adds the same amount")
    print("  to Z^2 and to B^2 (+2 each here) and H^2 is unchanged.")
    print("  Reports quoting rank d^1 = 4 and rank d^2 = 13 use the normalized")
    print("  convention; the unnormalized values here are 6 and 25.")
    print("")
    check("normalized dim C^1 = 6, C^2 = 18, C^3 = 54",
          (norm.dim_c1, norm.dim_c2, norm.dim_c3) == (6, 18, 54))
    check("normalized rank d^1 = 4", norm.rank_d1 == 4)
    check("normalized rank d^2 = 13", norm.rank_d2 == 13)
    check("normalized dim Z^2 = 5, dim B^2 = 4", (norm.dim_z2, norm.dim_b2) == (5, 4))
    check("normalized dim H^2 = 1", norm.dim_h2 == 1)
    check("both conventions agree on dim H^2", full.dim_h2 == norm.dim_h2)
    check("both conventions agree on dim H^1", full.dim_h1 == norm.dim_h1)
    check("rank d^1 differs by exactly 2 (degenerate directions)",
          full.rank_d1 - norm.rank_d1 == 2)
    check("dim Z^2 and dim B^2 both shift by exactly 2",
          full.dim_z2 - norm.dim_z2 == 2 and full.dim_b2 - norm.dim_b2 == 2)

    # ------------------------------------------------------------------
    # (b) the connecting-map cocycle for m = 1..6
    # ------------------------------------------------------------------
    rule("(b) connecting-map cocycle for 0 -> K_1 -> K_{m+1} -> K_m -> 0")
    print("  lift the K_m generator to K_{m+1} by the same formula, take its")
    print("  coboundary in K_{m+1}, then divide by 2^m to land in K_1.")
    expected = expected_eta_table()
    tables = []
    for m in range(1, 7):
        divisible, raw, reduced = connecting_cocycle(m, CHI_P_ONLY)
        tables.append(reduced)
        check("m = %d: d(lift) is divisible by 2^%d in every entry" % (m, m), divisible)
        check("m = %d: quotient table equals the expected eta table" % m,
              reduced == expected)
        nonzero = sorted((LABEL[g], LABEL[h]) for (g, h), v in reduced.items()
                         if v != (0, 0))
        want = sorted((a, b) for a in ("s", "sP") for b in ("s", "sP"))
        check("m = %d: support is exactly the four pairs from {s, sP}" % m,
              nonzero == want)
        check("m = %d: every nonzero value is the socle-vector (1,0)" % m,
              all(v == (1, 0) for v in reduced.values() if v != (0, 0)))
    check("the table is literally the same for all m = 1..6",
          all(t == tables[0] for t in tables))
    print("")
    print("  eta as a table of values in K_1 (basis: socle, head):")
    print_table(tables[0])
    print("")
    print("  raw coboundary before dividing, at m = 3 (values mod 2^4 = 16):")
    _, raw3, _ = connecting_cocycle(3, CHI_P_ONLY)
    print_table(raw3)
    print("  every nonzero raw entry is 2^3 = 8 times the socle-vector.")

    # ------------------------------------------------------------------
    # (c) eta is a nonzero class
    # ------------------------------------------------------------------
    rule("(c) eta is a 2-cocycle and is not a 2-coboundary")
    eta = c2_to_int(expected, GROUP)
    check("eta is a 2-cocycle (d^2 eta = 0)", full.is_cocycle(eta))
    check("eta is NOT a 2-coboundary", not full.is_coboundary(eta))
    check("eta generates H^2(V4; K_1) = C2",
          full.dim_h2 == 1 and full.is_cocycle(eta) and not full.is_coboundary(eta))
    check("eta != 0 in H^2(V4; K_1)",
          full.is_cocycle(eta) and not full.is_coboundary(eta))

    # explicit detecting functional, socle coordinate at (1,1) plus at (s,s)
    _, c2_index = tuple_index(2, GROUP)
    ell = (1 << (2 * c2_index[(E_ELT, E_ELT)])) | (1 << (2 * c2_index[(S_ELT, S_ELT)]))
    print("")
    print("  explicit detecting functional:")
    print("      ell(phi) = phi_socle(1,1) + phi_socle(s,s)  in F2")
    check("ell annihilates every 2-coboundary",
          all(f2_dot(ell, col) == 0 for col in full.d1))
    check("ell(eta) = 1", f2_dot(ell, eta) == 1)

    # ------------------------------------------------------------------
    # (d) convention analysis
    # ------------------------------------------------------------------
    rule("(d) convention analysis: quadratic monomials in x_P and x_s")
    print("  x_P and x_s are the degree-one generators dual to P and s, taken")
    print("  as F2-valued inhomogeneous 1-cocycles and pushed into K_1 through")
    print("  the socle.  soc (x) u v denotes the cup product (g,h) -> u(g)v(h)")
    print("  times the socle-vector.")
    print("")

    monomials = [
        ("soc (x) x_P^2", cup_socle(x_P, x_P)),
        ("soc (x) x_P x_s", cup_socle(x_P, x_s)),
        ("soc (x) x_s x_P", cup_socle(x_s, x_P)),
        ("soc (x) x_s^2", cup_socle(x_s, x_s)),
    ]
    all_ones = xor_tables(cup_socle(x_P, x_P), cup_socle(x_P, x_s), cup_socle(x_s, x_s))
    diag_bar = cup_socle(lambda g: x_P(g) ^ x_s(g), lambda g: x_P(g) ^ x_s(g))
    diag_poly = xor_tables(cup_socle(x_P, x_P), cup_socle(x_s, x_s))
    extra = [
        ("soc (x) (x_P^2 + x_P x_s + x_s^2)", all_ones),
        ("soc (x) (x_P + x_s) cup (x_P + x_s)", diag_bar),
        ("soc (x) (x_P^2 + x_s^2)", diag_poly),
    ]

    def classify(cx, tab, eta_int):
        v = c2_to_int(tab, GROUP)
        return {
            "cocycle": cx.is_cocycle(v),
            "zero": cx.is_coboundary(v),
            "is_eta": cx.is_coboundary(v ^ eta_int),
        }

    print("  P-only convention (the setting of this script):")
    print("  %-38s %-9s %-9s %-9s" % ("representative", "cocycle", "class 0", "class eta"))
    for name, tab in monomials + extra:
        r = classify(full, tab, eta)
        print("  %-38s %-9s %-9s %-9s" % (name, r["cocycle"], r["zero"], r["is_eta"]))
    print("")

    r_p2 = classify(full, cup_socle(x_P, x_P), eta)
    r_ps = classify(full, cup_socle(x_P, x_s), eta)
    r_sp = classify(full, cup_socle(x_s, x_P), eta)
    r_s2 = classify(full, cup_socle(x_s, x_s), eta)
    r_all = classify(full, all_ones, eta)
    r_dbar = classify(full, diag_bar, eta)
    r_dpol = classify(full, diag_poly, eta)

    check("all seven representatives are 2-cocycles",
          all(x["cocycle"] for x in (r_p2, r_ps, r_sp, r_s2, r_all, r_dbar, r_dpol)))
    check("[soc (x) x_P^2] = 0", r_p2["zero"] and not r_p2["is_eta"])
    check("[soc (x) x_P x_s] = 0", r_ps["zero"] and not r_ps["is_eta"])
    check("[soc (x) x_s x_P] = 0 (reversed bar orientation)",
          r_sp["zero"] and not r_sp["is_eta"])
    check("[soc (x) x_s^2] = eta", r_s2["is_eta"] and not r_s2["zero"])
    check("[soc (x) x_s^2] equals the connecting cocycle on the nose",
          c2_to_int(cup_socle(x_s, x_s), GROUP) == eta)
    check("all-ones representative soc (x) (x_P^2 + x_P x_s + x_s^2) ~ eta",
          r_all["is_eta"] and not r_all["zero"])
    check("diagonal square, bar level, soc (x) (x_P+x_s) cup (x_P+x_s) ~ eta",
          r_dbar["is_eta"] and not r_dbar["zero"])
    check("diagonal square, polynomial form, soc (x) (x_P^2 + x_s^2) ~ eta",
          r_dpol["is_eta"] and not r_dpol["zero"])
    check("the two forms of the diagonal square are cohomologous to each other",
          full.is_coboundary(c2_to_int(diag_bar, GROUP) ^ c2_to_int(diag_poly, GROUP)))

    rule("(d') the same monomials in the diagonal-extension convention")
    print("  For contrast only: now BOTH P and s act by M (action character")
    print("  chi = x_P + x_s).  The cochain spaces are the same, the")
    print("  coboundaries are not.")
    diagcx = Complex(GROUP, CHI_DIAGONAL, "unnormalized diagonal")
    div_d, _, red_d = connecting_cocycle(1, CHI_DIAGONAL)
    eta_d = c2_to_int(red_d, GROUP)
    print("")
    print("  dim H^2 in the diagonal convention = %d" % diagcx.dim_h2)
    check("diagonal convention: dim H^2 = 1", diagcx.dim_h2 == 1)
    check("diagonal convention: the connecting table is the same table",
          div_d and red_d == expected)
    check("diagonal convention: eta is a nonzero class",
          diagcx.is_cocycle(eta_d) and not diagcx.is_coboundary(eta_d))
    print("")
    print("  %-38s %-9s %-9s %-9s" % ("representative", "cocycle", "class 0", "class eta"))
    for name, tab in monomials + extra:
        r = classify(diagcx, tab, eta_d)
        print("  %-38s %-9s %-9s %-9s" % (name, r["cocycle"], r["zero"], r["is_eta"]))
    print("")
    d_p2 = classify(diagcx, cup_socle(x_P, x_P), eta_d)
    d_ps = classify(diagcx, cup_socle(x_P, x_s), eta_d)
    d_s2 = classify(diagcx, cup_socle(x_s, x_s), eta_d)
    d_dbar = classify(diagcx, diag_bar, eta_d)
    d_dpol = classify(diagcx, diag_poly, eta_d)
    check("diagonal convention: all three monomial classes equal eta",
          d_p2["is_eta"] and d_ps["is_eta"] and d_s2["is_eta"])
    check("diagonal convention: diagonal square, polynomial form, = 0",
          d_dpol["zero"] and not d_dpol["is_eta"])
    check("diagonal convention: diagonal square, bar level, = 0",
          d_dbar["zero"] and not d_dbar["is_eta"])

    rule("honest statement about the two conventions")
    print("  1. In the P-only convention used here (P acts by M, s acts")
    print("     trivially) the three monomial classes are")
    print("         [soc (x) x_P^2]   = 0")
    print("         [soc (x) x_P x_s] = 0")
    print("         [soc (x) x_s^2]   = eta")
    print("     and therefore the DIAGONAL SQUARE IS eta:")
    print("         [soc (x) (x_P + x_s)^2] = [soc (x) x_P^2] + [soc (x) x_s^2]")
    print("                                 = 0 + eta = eta.")
    print("")
    print("  2. The familiar statement 'the diagonal square is zero' belongs to")
    print("     the DIAGONAL-EXTENSION convention (both P and s act by M).")
    print("     There all three monomial classes are equal to eta, so")
    print("         [soc (x) (x_P + x_s)^2] = eta + eta = 0.")
    print("")
    print("  Both facts are verified above.  They are not in conflict: they are")
    print("  statements about two different coefficient modules.  Quoting the")
    print("  second one inside the first convention is the error this section")
    print("  is designed to prevent.")

    # ------------------------------------------------------------------
    rule("summary")
    total = len(RESULTS)
    passed = sum(1 for r in RESULTS if r)
    print("  checks passed: %d / %d" % (passed, total))
    print("  dim H^2(V4; K_1) = 1, generated by eta")
    print("  eta(g,h) = socle-vector when g and h both lie in {s, sP}, else 0")
    print("")
    if passed == total:
        print("VERDICT: ALL PASS")
        return 0
    print("VERDICT: FAILURES PRESENT")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())

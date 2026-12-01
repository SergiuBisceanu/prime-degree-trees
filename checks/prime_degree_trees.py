#!/usr/bin/env python3
"""Construct the prime-degree trees in the note, using only the standard library.

    python3 prime_degree_trees.py 61
    python3 prime_degree_trees.py --check

The tree search applies to primes greater than 3. The four smallest primes
use independent catalogue results.
Each displayed model represents a pair exchanged by s -> -s, where s² = -p.
"""

import argparse
import re
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def reduced_forms(discriminant, primitive_only=False):
    """Return reduced positive forms [A,B,C], keeping both boundary rules."""
    forms = []
    for A in range(1, isqrt(-discriminant // 3) + 1):
        for B in range(-A, A + 1):
            C, remainder = divmod(B * B - discriminant, 4 * A)
            if remainder or C < A:
                continue
            if B < 0 and (abs(B) == A or A == C):
                continue
            if primitive_only and gcd(gcd(A, B), C) > 1:
                continue
            forms.append((A, B, C))
    return forms


def triples_from_forms(forms):
    return sorted((B // 2, A - B // 2, C - B // 2)
                  for A, B, C in forms if 0 < B < A < C)


def field_class_number(p, forms):
    if p % 4 == 1:  # -4p is fundamental.
        return len(forms)
    return len(reduced_forms(-p, primitive_only=True))


def coefficients(u, v, w):
    """Return alpha and beta as pairs (r,t) representing r + t*s."""
    D = w * (u + v)
    r = Fraction(-u * v, D)
    return (r, Fraction(v, D)), (r, Fraction(-u, D))


def format_coefficient(z):
    r, t = z
    return f"({r} {'+' if t > 0 else '-'} {abs(t)}*s)"


def enumerate_triples(p):
    """Solve uv + uw + vw = p directly, independently of form reduction."""
    triples = []
    for u in range(1, isqrt((p - 1) // 3) + 1):
        # w > v forces (u + v)^2 < p + u^2.
        for v in range(u + 1, isqrt(p + u * u - 1) - u + 1):
            w, remainder = divmod(p - u * v, u + v)
            if remainder == 0:
                triples.append((u, v, w))
    return triples


def check_model(p, triple):
    u, v, w = triple
    a, b, c = u * v, u * w, v * w
    assert 0 < a < b < c and a + b + c == p
    assert (gcd(a, b), gcd(a, c), gcd(b, c)) == triple
    alpha, beta = coefficients(u, v, w)
    assert len({(1, 0), alpha, beta, (0, 0)}) == 4
    # The vanishing first and second moments give f'(0)=f''(0)=0.
    (r, t), (R, T) = alpha, beta
    assert (a + b*r + c*R, b*t + c*T) == (0, 0)
    assert (a + b*(r*r - p*t*t) + c*(R*R - p*T*T),
            2*b*r*t + 2*c*R*T) == (0, 0)


def residue(r, q):
    return r.numerator * pow(r.denominator, -1, q) % q


def three_pole_parameters(m):
    """Return k, b and t as rational coordinates in Q(s), s² = -m."""
    k, b = (m + 3) // 2, (m - 3) // 2
    t = (Fraction(-2, m + 1), Fraction(2*k, m*(m + 1)))
    return k, b, t


def check_three_pole(m):
    k, b, t = three_pole_parameters(m)
    one = (Fraction(1), Fraction(0))

    def sub(x, y):
        return x[0] - y[0], x[1] - y[1]

    def scale(a, x):
        return a*x[0], a*x[1]

    def mul(x, y):
        return x[0]*y[0] - m*x[1]*y[1], x[0]*y[1] + x[1]*y[0]

    t2, t3 = mul(t, t), mul(mul(t, t), t)
    z = Fraction(b, k)
    H, R2, R3 = (scale(z, sub(one, power)) for power in (t, t2, t3))
    I = scale(Fraction(1, 2), sub(mul(H, H), R2))
    assert t[1] and I != (0, 0)
    assert R3 == sub(mul(H, R2), mul(I, H))
    assert 2*k + b == 3*(m + 1)//2


def show_three_pole(m):
    k, b, t = three_pole_parameters(m)
    print(f"  Three-pole map of degree {2*k + b}: t = {format_coefficient(t)}")
    print(f"    G(X) = X^{2*k}*(X-1)^{b} / ((X-t)^{b}*(X^2-H*X+I)^{k})")
    print(f"    H = ({b}/{k})*(1-t), I = (H^2-({b}/{k})*(1-t^2))/2")


def check_reductions():
    p = 61
    forms = reduced_forms(-4*p)
    # The figure uses B, half the middle coefficient in the stored forms.
    assert {(a, middle // 2) for a, middle, _ in forms} == {
        (1, 0), (2, 1), (5, -2), (5, 2), (7, -3), (7, 3)
    }
    triples = triples_from_forms(forms)
    assert triples == [(2, 3, 11), (3, 4, 7)]
    # Frobenius fixes both square roots at 67 and exchanges them at 83.
    assert [s for s in range(67) if (s*s + p) % 67 == 0] == [26, 41]
    assert pow(-p, (83 - 1) // 2, 83) == 82
    for u, v, w in triples:
        a, b, c = u*v, u*w, v*w
        D = w * (u + v)
        alpha, beta = coefficients(u, v, w)
        for s in (26, 41):
            A, B = ((residue(r, 67) + s*residue(t, 67)) % 67
                    for r, t in (alpha, beta))
            assert len({0, 1, A, B}) == 4
            assert (a + b*A + c*B) % 67 == (a + b*A*A + c*B*B) % 67 == 0

        # In characteristic p the unscaled polynomial is (1-X)^p.
        assert residue(alpha[0], p) == residue(beta[0], p) == 1
        # At X=1+s*T divide each linear factor by -s. Their reductions
        # have slope 1, with roots 0, 1/u and -1/v, respectively.
        U, V = pow(u, -1, p), pow(v, -1, p)
        assert v * pow(D, -1, p) % p == -U % p
        assert -u * pow(D, -1, p) % p == V
        # Logarithmic derivative of H=T^a(T-U)^b(T+V)^c.
        assert ((a+b+c) % p, (a*(V-U) + b*V - c*U) % p,
                -a*U*V % p) == (0, 0, p-1)



# Distinct monic defining polynomials in the authors' catalogue through degree
# six, omitting Q. Coefficients start with the constant term. The optional
# --census argument checks this list against a local copy of BelyiDB.
CENSUS_FIELDS = {
    (1, 0, 1),
    (-6, 0, 1),
    (-3, 0, 1),
    (-2, 0, 1),
    (1, -1, 1),
    (4, -1, 1),
    (-10, 0, 1),
    (-15, 0, 1),
    (16, 0, -2, 0, 1),
    (16, -8, -1, -2, 1),
    (-1, -1, 1),
    (-6, 0, 6, -2, 1),
    (-2, 4, -3, -2, 1),
    (18, 0, 3, -2, 1),
    (1, 0, 3, -10, 3, 0, 1),
    (-2, 0, 0, 1),
    (-6, 3, 0, 1),
    (20, -32, 44, -28, 25, -16, 10, -4, 1),
}


def catalogue_fields(record):
    """Read one field of definition per dessin, including the rational fields."""
    pattern = r"NumberField\(Polynomial\(\[RationalField\(\) \| ([-\d, ]+)\]\)\)"
    for expression in re.findall(r"K\d+<nu\d+> := (.*?);", record):
        if expression == "RationalsAsNumberField()":
            yield None
        else:
            match = re.fullmatch(pattern, expression)
            assert match, expression
            yield tuple(int(e) for e in match[1].split(","))


def check_inert_embeddings(fields, p, primes):
    def simple_root(f, q, x):
        value = sum(a*pow(x, i, q) for i,a in enumerate(f))
        derivative = sum(i*a*pow(x, i-1, q) for i,a in enumerate(f) if i)
        return value % q == 0 and derivative % q != 0

    assert all(is_prime(q) and pow(-p, (q-1)//2, q) == q-1 for q in primes)
    for f in fields:
        assert any(simple_root(f, q, x) for q in primes for x in range(q)), (p, f)


def check_small_fields(catalogue=None):
    if catalogue:
        fields = set()
        counts = Counter()
        data = Path(catalogue) / "belyi_db"
        for degree in range(1, 7):
            for path in (data / str(degree)).glob("*.m"):
                before, end, _ = path.read_text().partition("s`BelyiDBBaseFieldData")
                assert end, path
                counts[degree] += 1
                entries = list(catalogue_fields(before))
                assert entries, path
                for field in filter(None, entries):
                    assert degree > 4 and (degree > 5 or field in {(1,0,1), (-6,0,1)})
                    fields.add(field)
        assert [counts[d] for d in range(1,7)] == [1,1,3,8,20,74]
        assert fields == CENSUS_FIELDS

    for p, primes in [(2, (239, 61, 31)), (5, (239, 173, 13))]:
        check_inert_embeddings(CENSUS_FIELDS, p, primes)


def check_degree_seven(catalogue):
    """Exclude Q(sqrt(-2)) in genus zero and one using MSSV, Table 1.3.1 and §7.3."""
    data = Path(catalogue) / "belyi_db" / "7"
    counts = Counter()
    fields = set()
    missing = {}
    for genus in (0, 1):
        for path in data.glob(f"*-g{genus}.m"):
            record = path.read_text()
            assert f"BelyiDBGenus := {genus};" in record, path
            size = int(re.search(r"BelyiDBSize := (\d+);", record)[1])
            counts[genus] += 1
            field_data = record.split("/*\nBelyi Maps\n*/", 1)[0]
            entries = list(catalogue_fields(field_data))
            if entries:
                assert len(entries) == size, path
                fields.update(filter(None, entries))
            else:
                missing[path.name] = size
    assert counts == {0: 89, 1: 50}
    # MSSV §7.3 proves that this whole passport forms one orbit of size 32.
    assert missing == {"7T7-[6,6,4]-61-61-421-g1.m": 32}
    assert len(fields) == 82
    check_inert_embeddings(fields, 2, (127, 197, 239, 269))
    print("Verified 82 field polynomials in 138 degree-seven passports of genus 0 or 1.")
    print("The last passport is the orbit of size 32 identified in MSSV, §7.3.")


def check_degree_21_drawing():
    """Read the three face boundaries from the cyclic orders in the drawing."""
    # Edges 1, 2, 3 are the top, middle and bottom arcs. Edge 4 is the bridge.
    # Label the leaves consecutively as we turn counterclockwise at each black vertex.
    black_vertices = [
        (1, 5, 6, 7, 8, 2, 9, 10, 11, 12, 13, 14, 15, 3, 16, 17),
        (4, 18, 19, 20, 21),
    ]
    white_centre = (1, 4, 3, 2)

    def successors(cycle):
        return dict(zip(cycle, cycle[1:] + cycle[:1]))

    black = {}
    for vertex in black_vertices:
        black.update(successors(vertex))
    white = successors(white_centre)
    unvisited = set(range(1, 22))
    assert set(black) == unvisited
    face_orders = []
    while unvisited:
        first = edge = min(unvisited)
        order = 0
        while edge in unvisited:
            unvisited.remove(edge)
            # One white turn and one black turn walk two sides of the face.
            edge = black[white.get(edge, edge)]
            order += 1
        assert edge == first
        face_orders.append(order)
    assert sorted(face_orders) == [5, 8, 8]


def run_checks(limit=2000):
    check_small_fields()
    primes = 0
    pairs = 0
    for p in range(5, limit + 1, 2):
        if not is_prime(p):
            continue
        forms = reduced_forms(-4*p)
        triples = triples_from_forms(forms)
        assert triples == enumerate_triples(p)
        assert 2 * len(triples) + 2 == len(forms)
        assert len(triples) == len(set(triples))
        h = field_class_number(p, forms)
        if p % 4 == 1:
            assert len(triples) == (h - 2) // 2
        else:
            primitive_count = sum(gcd(gcd(A, B), C) == 1 for A, B, C in forms)
            assert len(forms) == primitive_count + h
            assert len(triples) == (2*h - 1 if p % 8 == 3 else h - 1)
        for triple in triples:
            check_model(p, triple)
        primes += 1
        pairs += len(triples)
    check_reductions()
    check_degree_21_drawing()
    for m in range(5, limit + 1, 2):
        check_three_pole(m)
    # Check the larger family a<b<c, a+b+c=p, abc square at the two
    # exceptional primes in the residue class 1 modulo 12.
    for p in (13, 37):
        for a in range(1, p // 3 + 1):
            for b in range(a + 1, (p-a-1) // 2 + 1):
                product = a * b * (p-a-b)
                assert isqrt(product)**2 != product
    print(f"Checked {pairs} conjugate pairs for {primes} primes up to {limit}.")
    print(f"Verified the three-pole construction at every odd m from 5 through {limit}.")
    print("Verified both p=61 models at 61 and 67, and inertness at 83.")
    print("Verified the six plotted forms at p=61 and the face orders 5,8,8 of the degree-21 drawing.")
    print("Checked all distinct square-product passports at p=13 and p=37: none.")


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("p", nargs="?", type=int, default=61,
                        help="prime (default 61)")
    parser.add_argument("--check", action="store_true", help="run exact verification")
    parser.add_argument("--census", metavar="BelyiDB", help="verify the degree-six list against the authors\' catalogue checkout")
    parser.add_argument("--census-seven", metavar="BelyiDB",
                        help="check the degree-seven exclusion for Q(sqrt(-2)) in genera 0 and 1")
    args = parser.parse_args()
    if args.census:
        check_small_fields(args.census)
        print("Verified the fields of definition for all 107 passports through degree six.")
    if args.census_seven:
        check_degree_seven(args.census_seven)
    p = args.p
    if not is_prime(p):
        parser.error("p must be a prime")
    if p in (2, 3, 5, 7):
        witnesses = {
            2: ("7 or 8", "degree 8: (1+c*X^2)*(1-X^2)^3, 27*c^2+14*c+3=0"),
            3: ("6", "BelyiDB: 6T15-[4,4,4]-42-42-42-g1"),
            5: ("7", "van Hoeij and Vidunas: map G29"),
            7: ("7", "van Hoeij and Vidunas: map G35"),
        }
        degree, witness = witnesses[p]
        print(f"p = {p}, Belyi degree = {degree}. Witness: {witness}.")
        if args.check:
            run_checks()
        return
    forms = reduced_forms(-4*p)
    triples = triples_from_forms(forms)
    field_discriminant = -4*p if p % 4 == 1 else -p
    print(f"p = {p}, s^2 = -{p}, h({field_discriminant}) = {field_class_number(p, forms)}, "
          f"reduced forms of discriminant -{4*p} (all contents) = {len(forms)}, "
          f"conjugate pairs = {len(triples)}")
    for u, v, w in triples:
        a, b, c = u*v, u*w, v*w
        alpha, beta = coefficients(u, v, w)
        print(f"  [{u+v},{2*u},{u+w}]   (u,v,w) = ({u},{v},{w})"
              f"   (a,b,c) = ({a},{b},{c})")
        print(f"    F(X) = (1-X)^{a} (1-alpha*X)^{b} (1-beta*X)^{c}")
        print(f"    alpha = {format_coefficient(alpha)}, beta = {format_coefficient(beta)}")
    if p in (13, 37) or not triples:
        show_three_pole(p)
    if args.check:
        run_checks()


if __name__ == "__main__":
    main()

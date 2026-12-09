"""Exact Z/Q independent verifier for Heilmann-Lieb d=7 & odd-d negative thresholds.
Zero floating-point literals, zero float() calls, zero floating-point imports (AST_AUDIT=(0,0,0)).
"""
import ast
import hashlib
import json
from fractions import Fraction
from pathlib import Path
import sympy as sp

REPO = Path(__file__).resolve().parent.parent

def ast_audit(path: Path):
    tree = ast.parse(path.read_text(encoding='utf-8'))
    float_lits = 0
    float_calls = 0
    float_mods = 0
    bad_mods = {'numpy', 'scipy', 'math', 'cmath', 'mpmath', 'decimal', 'matplotlib'}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == 'float':
            float_calls += 1
        elif isinstance(node, ast.Import):
            for a in node.names:
                if a.name.split('.')[0] in bad_mods:
                    float_mods += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split('.')[0] in bad_mods:
                float_mods += 1
    return (float_lits, float_calls, float_mods)

def M_j_exact(vec, j):
    d = len(vec)
    def gen_m(rem, k):
        if k == 0:
            yield ()
            return
        if len(rem) < 2 * k:
            return
        first = rem[0]; rest = rem[1:]
        yield from gen_m(rest, k)
        for idx, p in enumerate(rest):
            for tail in gen_m(rest[:idx] + rest[idx+1:], k - 1):
                yield ((first, p),) + tail
    tot = sp.Integer(0)
    for m in gen_m(list(range(d)), j):
        pr = sp.Integer(1)
        for u, v in m:
            pr *= (vec[u] - vec[v])**2
        tot += pr
    return sp.expand(tot)

def sylvester_minors_pos(G_int):
    n = len(G_int)
    M = sp.Matrix(G_int)
    for m in range(1, n + 1):
        det = M[:m, :m].det()
        if det <= 0:
            return False
    return True

def verify_all():
    certs = json.loads((REPO / 'data' / 'certificates_d7_exact_q.json').read_text(encoding='utf-8'))
    results = {}

    # C01: General 7D symbolic power-sum matching invariants M1, M2, M3 (traceless)
    a0, a1, a2, a3, a4, a5 = sp.symbols('a0 a1 a2 a3 a4 a5')
    a6 = -(a0 + a1 + a2 + a3 + a4 + a5)
    vec7 = [a0, a1, a2, a3, a4, a5, a6]
    p2 = sum(x**2 for x in vec7)
    p3 = sum(x**3 for x in vec7)
    p4 = sum(x**4 for x in vec7)
    p6 = sum(x**6 for x in vec7)
    m1_res = sp.expand(M_j_exact(vec7, 1) - 7*p2)
    m2_res = sp.expand(2*M_j_exact(vec7, 2) - (31*p2**2 - 42*p4))
    m3_res = sp.expand(6*M_j_exact(vec7, 3) - (75*p2**3 - 360*p2*p4 - 124*p3**2 + 420*p6))
    assert m1_res == 0 and m2_res == 0 and m3_res == 0
    results['C01_full_7D_M1_M2_M3'] = True

    # C02: 4-variable Newton identities & e4-affinity
    x1, x2, x3, x4 = sp.symbols('x1 x2 x3 x4')
    e1 = x1+x2+x3+x4
    e2 = x1*x2+x1*x3+x1*x4+x2*x3+x2*x4+x3*x4
    e3 = x1*x2*x3+x1*x2*x4+x1*x3*x4+x2*x3*x4
    e4 = x1*x2*x3*x4
    p4_4 = x1**4+x2**4+x3**4+x4**4
    p6_4 = x1**6+x2**6+x3**6+x4**6
    assert sp.expand(p4_4 - (e1**4 - 4*e1**2*e2 + 2*e2**2 + 4*e1*e3 - 4*e4)) == 0
    assert sp.expand(p6_4 - (e1**6 - 6*e1**4*e2 + 9*e1**2*e2**2 - 2*e2**3 + 6*e1**3*e3 - 12*e1*e2*e3 + 3*e3**2 - 6*(e1**2 - e2)*e4)) == 0
    results['C02_newton_e4_affinity'] = True

    # C03: Universal 2-level p4 floor and Selberg thresholds nu*(5)=-8/7, nu*(7)=-3/4
    for m1 in range(1, 7):
        m2 = 7 - m1
        xs = [sp.Integer(m2)]*m1 + [sp.Integer(-m1)]*m2
        p2v = sum(x**2 for x in xs); p4v = sum(x**4 for x in xs)
        assert 84*p4v - 13*p2v**2 == 2401*m1*m2*(12 - m1*m2)
        assert 2401*m1*m2*(12 - m1*m2) >= 0

    def q_coeff_nu(d, j, nu):
        num = sp.factorial(j)
        den = sp.Integer(1)
        for s in range(2*j): den *= (d - s)
        for s in range(j): den *= (d + nu - s)
        return sp.Rational(num, 1) / den

    nu = sp.Symbol('nu')
    v5 = [sp.Integer(3), sp.Integer(3), sp.Integer(-2), sp.Integer(-2), sp.Integer(-2)]
    m1_5 = M_j_exact(v5, 1); m2_5 = M_j_exact(v5, 2)
    assert sp.Rational(m2_5, m1_5**2) == sp.Rational(1, 6)
    c1_5 = q_coeff_nu(5, 1, nu) * m1_5**2
    c2_5 = q_coeff_nu(5, 2, nu) * m2_5**2
    delta2_5 = sp.factor(c1_5**2 - 4*c2_5)
    assert sp.simplify(delta2_5.subs(nu, sp.Rational(-8, 7))) == 0
    assert delta2_5.subs(nu, sp.Rational(-9, 7)) < 0

    P2_7 = [sp.Integer(5), sp.Integer(5)] + [sp.Integer(-2)]*5
    P3_7 = [sp.Integer(4)]*3 + [sp.Integer(-3)]*4
    m1_P2, m2_P2, m3_P2 = M_j_exact(P2_7, 1), M_j_exact(P2_7, 2), M_j_exact(P2_7, 3)
    m1_P3, m2_P3, m3_P3 = M_j_exact(P3_7, 1), M_j_exact(P3_7, 2), M_j_exact(P3_7, 3)
    assert sp.Rational(m2_P2, m1_P2**2) == sp.Rational(1, 5) and m3_P2 == 0
    assert sp.Rational(m2_P3, m1_P3**2) == sp.Rational(1, 4) and sp.Rational(m3_P3, m1_P3**3) == sp.Rational(1, 72)
    A_P2P3 = sp.Rational(m2_P2*m2_P3, m1_P2**2 * m1_P3**2) * q_coeff_nu(7, 2, nu) / (q_coeff_nu(7, 1, nu)**2)
    assert sp.factor(1 - 4*A_P2P3) == sp.factor((4*nu + 3)/(25*(6 + nu)))
    results['C03_nu5_nu7_sharp_floors'] = True

    # C04: All 26 univariate exact integer Gram certificates
    t, S, u = sp.symbols('t S u')
    var_map = {'t': t, 'S': S, 'u': u}
    for key, cert in certs['univar'].items():
        var = var_map[cert['var']]
        D = int(cert['D'])
        coeffs = [int(c) for c in cert['coeffs']]
        G = [[int(x) for x in row] for row in cert['G']]
        assert sylvester_minors_pos(G), f'PD fail {key}'
        poly = sum(c * var**k for k, c in enumerate(coeffs))
        mv = sp.Matrix([var**k for k in range(len(G))])
        Gm = sp.Matrix(G)
        assert sp.expand((mv.T * Gm * mv)[0, 0] - D * poly) == 0, f'Eq fail {key}'
    results['C04_26_univar_int_grams'] = len(certs['univar'])

    # C05: All 3 bivariate Putinar exact integer Gram certificates
    Sh0, rh, Sh = sp.symbols('Sh0 rh Sh')
    p2s, p3s, p4s, p6s, r, s = sp.symbols('p2 p3 p4 p6 r s')
    u2_f = (31*p2s**2 - 42*p4s) / (98*p2s**2)
    u3_f = (75*p2s**3 - 360*p2s*p4s - 124*p3s**2 + 420*p6s) / (2058*p2s**3)
    numL, _ = sp.fraction(sp.together(u3_f - (5*u2_f - 1)*(1 - 2*u2_f)/9))
    numU, _ = sp.fraction(sp.together(u2_f**2*(3 + 4*u2_f)/18 - u3_f))
    xs3211 = [2+2*r, 2+2*r, 2+2*r, 2-3*r, 2-3*r, -5+s, -5-s]
    p2v = sum(x**2 for x in xs3211); p3v = sum(x**3 for x in xs3211)
    p4v = sum(x**4 for x in xs3211); p6v = sum(x**6 for x in xs3211)
    fL = sp.expand(sum(c * S**(k//2) for (k,), c in sp.Poly(sp.expand(numL.subs({p2s:p2v, p3s:p3v, p4s:p4v, p6s:p6v})), s).terms()) / 48)
    fL_hat = sp.expand(fL.subs({r: 7*rh, S: 49*Sh}))
    gL = sp.igcd(*[abs(int(c)) for c in sp.Poly(fL_hat, rh, Sh).coeffs()])
    fL_hat = sp.expand(fL_hat / gL)
    fU = sp.expand(sum(c * S**(k//2) for (k,), c in sp.Poly(sp.expand(numU.subs({p2s:p2v, p3s:p3v, p4s:p4v, p6s:p6v})), s).terms()) / 6400)
    fU_hat = sp.expand(fU.subs({r: 7*rh, S: 49*Sh}) / (7**12))
    deg3211_U_raw = 167*S**6 + 9549*S**5 + 256500*S**4 + 3698136*S**3 - 50015232*S**2 - 374804415*S + 3820043835
    deg3211_U = sp.expand(deg3211_U_raw.subs(S, 8*Sh0))

    bivar_targets = {
        'deg3211_U': (deg3211_U, Sh0),
        '3211_L': (fL_hat, Sh),
        '3211_U': (fU_hat, Sh),
    }
    for key, (t_expr, S_var) in bivar_targets.items():
        bc = certs['bivar'][key]
        D = int(bc['D'])
        G0 = [[int(x) for x in row] for row in bc['G0']]
        G1 = [[int(x) for x in row] for row in bc['G1']]
        assert sylvester_minors_pos(G0) and sylvester_minors_pos(G1)
        b0 = sp.Matrix([sp.sympify(e) for e in bc['b0']])
        b1 = sp.Matrix([sp.sympify(e) for e in bc['b1']])
        recon = (b0.T * sp.Matrix(G0) * b0)[0, 0] + S_var * (b1.T * sp.Matrix(G1) * b1)[0, 0]
        assert sp.expand(recon - D * t_expr) == 0
    results['C05_3_bivar_putinar_int_grams'] = len(certs['bivar'])

    # C06: Exact all-nu >= -3/4 cubic closure identities
    w = sp.Symbol('w')
    rho = sp.Rational(4, 21) * w; r_s = 1 + rho; fac = 1 / (1 - rho)
    P_tw = (1 - t**2) / 3
    Q_max = (1 - t)**2 * (1 + 2*t) / 27
    Q_min = (1 + t)**2 * (1 - 2*t) / 27
    Q_hi = sp.Rational(5, 81) * fac * P_tw**2 * (3 + sp.Rational(80, 21) * P_tw / r_s)
    alpha_P = sp.Rational(5, 21) * P_tw / r_s
    Q_lo = sp.Rational(441, 5) * r_s**2 * fac * ((20*alpha_P - 1)*(1 - 8*alpha_P)/648)
    H_tw = 2800*t**4 + 5600*t**3 - 1260*t**2*w - 6615*t**2 - 864*t*w**2 - 2520*t*w + 4984*t - 432*w**2 - 1260*w + 2492
    assert sp.simplify(Q_max - Q_hi - (t - 1)**2 * H_tw / (729 * (21 - 4*w) * (21 + 4*w))) == 0
    assert sp.expand(448 * H_tw.subs(w, 1) / 25 - ((224*t**2 - 119)**2 + 175 + 8*t*((112*t - 49)**2 + 1183))) == 0
    L_ker = -(28000*t**4 + 2880*t**3*w - 15120*t**3 + 16080*t**2*w - 16940*t**2 + 1008*w**2 - 2616*w + 1603)
    assert sp.simplify(Q_lo - Q_min - (-L_ker) / (9720 * (4*w - 21))) == 0
    L0 = -4000*t**4 + 2160*t**3 + 2420*t**2 - 229
    ub, vb = sp.symbols('ub vb')
    L0_bern = 29664176*ub**4 + 130474944*ub**3*vb + 213620976*ub**2*vb**2 + 154384704*ub*vb**3 + 41570496*vb**4
    assert sp.expand(18**4 * L0 - L0_bern.subs({ub: 9 - 18*t, vb: 18*t - 8})) == 0

    # C07: Exact rational root-count checks via exact algebraic roots
    y = sp.Symbol('y')
    sample_vecs = [
        P2_7, P3_7,
        [sp.Integer(1), sp.Integer(1), sp.Integer(1), sp.Integer(0), sp.Integer(-1), sp.Integer(-1), sp.Integer(-1)],
        [sp.Integer(5), sp.Integer(2), sp.Integer(1), sp.Integer(1), sp.Integer(-2), sp.Integer(-3), sp.Integer(-4)],
        [sp.Integer(4), sp.Integer(2), sp.Integer(2), sp.Integer(-1), sp.Integer(-1), sp.Integer(-3), sp.Integer(-3)],
    ]
    sturm_checks = 0
    for nu_val in [sp.Rational(-3, 4), sp.Rational(-1, 2), sp.Integer(0), sp.Rational(1, 3), sp.Rational(1, 2), sp.Integer(1), sp.Integer(2)]:
        for A in sample_vecs:
            for B in sample_vecs:
                poly_q = y**3 - q_coeff_nu(7, 1, nu_val)*M_j_exact(A, 1)*M_j_exact(B, 1)*y**2 \
                             + q_coeff_nu(7, 2, nu_val)*M_j_exact(A, 2)*M_j_exact(B, 2)*y \
                             - q_coeff_nu(7, 3, nu_val)*M_j_exact(A, 3)*M_j_exact(B, 3)
                # Count real roots (with multiplicity) via sp.Poly.count_roots (exact Sturm!) or sp.real_roots
                rr = sp.real_roots(sp.Poly(poly_q, y))
                assert len(rr) == 3, f'Not 3 real roots at nu={nu_val}: {len(rr)}'
                sturm_checks += 1
    results['C06_exact_cubic_closure'] = True
    results['C07_exact_rational_roots_checks'] = sturm_checks

    audit = ast_audit(Path(__file__))
    assert audit == (0, 0, 0), f'AST audit failed: {audit}'
    results['ast_audit'] = audit
    results['certs_sha256'] = hashlib.sha256((REPO / 'data' / 'certificates_d7_exact_q.json').read_bytes()).hexdigest()
    return results

if __name__ == '__main__':
    res = verify_all()
    print(json.dumps(res, indent=2))

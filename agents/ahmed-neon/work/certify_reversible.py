#!/usr/bin/env python3
"""
Exact rational (Q) certification of counterexamples to reversible induced-domain (M)
for symmetric homogeneous threshold Manna networks (P, thr_M) and zero-self-loop variants.

Every assertion uses ONLY exact fractions.Fraction arithmetic (zero floating-point reliance).
"""
from fractions import Fraction as F


def inv_det_Q(A):
    """Exact Gauss-Jordan inverse and determinant over Q."""
    n = len(A)
    M = [[F(A[i][j]) for j in range(n)] + [F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    det = F(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if M[r][col] != 0), None)
        assert piv is not None, "Singular matrix"
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        d = M[col][col]
        det *= d
        M[col] = [x / d for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [M[r][j] - f * M[col][j] for j in range(2 * n)]
    invA = [M[i][n:] for i in range(n)]
    # Verify A * invA == I exactly over Q
    for i in range(n):
        for j in range(n):
            s = sum(A[i][k] * invA[k][j] for k in range(n))
            assert s == (F(1) if i == j else F(0))
    return invA, det


def simple_directed_cycles_Q(P):
    """Enumerate all simple directed cycles of P (including length-1 self-loops and both orientations of >=3-cycles)."""
    m = len(P)
    cycles = []
    for start in range(m):
        stack = [(start, [start], F(1))]
        while stack:
            u, path, w = stack.pop()
            if P[u][start] != 0:
                cycles.append((tuple(path), w * P[u][start]))
            for v in range(start + 1, m):
                if v not in path and P[u][v] != 0:
                    stack.append((v, path + [v], w * P[u][v]))
    return cycles


def exact_thr_inf_Q(P):
    """Exact m_P^inf, G_P, det(I-P), Lambda_P via Cycle-Adjugate over Q."""
    m = len(P)
    L = [[F(1 if i == j else 0) - P[i][j] for j in range(m)] for i in range(m)]
    G, detL = inv_det_Q(L)
    assert detL > 0
    for i in range(m):
        for j in range(m):
            assert G[i][j] >= 0, "Negative Green entry"
    cycles = simple_directed_cycles_Q(P)
    Lam = [[F(0) for _ in range(m)] for _ in range(m)]
    for verts, w in cycles:
        k = len(verts)
        subG = [[G[verts[a]][verts[b]] for b in range(k)] for a in range(k)]
        inv_sub, det_sub = inv_det_Q(subG)
        for a in range(k):
            for b in range(k):
                Lam[verts[a]][verts[b]] += w * det_sub * inv_sub[a][b]
    m_vec = [F(1, 2) * (F(1) + sum(Lam[i])) for i in range(m)]
    return m_vec, G, detL, Lam, cycles


def exp_neg_upper_Q(x):
    """
    Purely rational upper bound on exp(-x) for x >= 0:
    Since e > 2, e^{-x} <= 2^{-min(200, floor(x))} = 1 / 2^{min(200, floor(x))}.
    """
    assert x >= 0
    k = min(200, int(x))
    return F(1, 1 << k)


def find_and_verify_t_hi(A, G):
    """Construct integer vector t_hi >= 0 with (I - A^T) t_hi >= 1 strictly verified over Q."""
    n = len(A)
    # Row sums of G^T (i.e. column sums of G) give G^T 1; scale by 11/10 and ceil, bump if needed
    for num, den in [(11, 10), (6, 5), (3, 2), (2, 1), (3, 1)]:
        t_hi = []
        for i in range(n):
            val = F(num, den) * sum(G[j][i] for j in range(n))
            ti = int(val) + (1 if val > int(val) else 0)
            t_hi.append(ti)
        # Check (I - A^T) t_hi >= 1 entrywise over Q!
        ok = True
        for i in range(n):
            lhs = t_hi[i] - sum(A[j][i] * t_hi[j] for j in range(n))
            if lhs < 1:
                ok = False
                break
        if ok:
            return t_hi
    raise RuntimeError("Failed to find t_hi")


def verify_finite_M0_Q(name, P, U_size, M0_candidate, eta_P, eta_Q, u_target):
    """
    Certify purely over Q that for EVERY integer M >= M0_candidate:
        (G_Q^T (m_P^(M)|_U / M - m_Q^(M) / M))_{u_target} < 0.
    Uses the self-contained bound proved in results/reversible.tex:
      |m_A^(M)(x)/M - m_A^inf(x)| <= eps_A + (n_A * (2^{n_A - 1} + 1) / det(I - A)) * eps_A
                                     + sum_{x, y: A_{yx} > 0} 2 (t_hi(y) + 1) * exp(-2 M eta_A^2 / (d_in(x)^2 (t_hi(y) + 1)))
    where eps_A = eta_A + 2 / M.
    Note that for fixed eta_A > 0, the RHS is STRICTLY DECREASING in M for all M >= M0!
    """
    m = len(P)
    n = U_size
    for i in range(m):
        for j in range(m):
            assert P[i][j] >= 0 and P[i][j] == P[j][i]
        assert sum(P[i]) <= 1

    Q = [[P[i][j] for j in range(n)] for i in range(n)]
    mQ, GQ, detIQ, LamQ, cycQ = exact_thr_inf_Q(Q)
    mP, GP, detIP, LamP, cycP = exact_thr_inf_Q(P)

    d = [mP[i] - mQ[i] for i in range(n)]
    v = [sum(GQ[x][u] * d[x] for x in range(n)) for u in range(n)]
    gap = -v[u_target]
    assert gap > 0, f"Not negative at u={u_target}: {v[u_target]}"
    col_sum = sum(GQ[x][u_target] for x in range(n))

    tQ = find_and_verify_t_hi(Q, GQ)
    tP = find_and_verify_t_hi(P, GP)

    def bound_A(A, detIA, t_hi, M, eta):
        k = len(A)
        eps = eta + F(2, M)
        p_I = F(k * ((1 << (k - 1)) + 1), 1) * eps / detIA
        p_R = F(0)
        for x in range(k):
            d_in = sum(1 for y in range(k) if A[y][x] > 0)
            for y in range(k):
                if A[y][x] > 0:
                    ty = t_hi[y] + 1
                    exponent = F(2 * M) * eta * eta / F(d_in * d_in * ty)
                    p_R += F(2 * ty) * exp_neg_upper_Q(exponent)
        return eps, p_I, p_R, eps + p_I + p_R

    epsP, pIP, pRP, errP = bound_A(P, detIP, tP, M0_candidate, eta_P)
    epsQ, pIQ, pRQ, errQ = bound_A(Q, detIQ, tQ, M0_candidate, eta_Q)
    total_err = col_sum * (errP + errQ)
    assert total_err < gap, f"Bound too loose: total_err={float(total_err)} >= gap={float(gap)}"

    print(f"============================================================")
    print(f"CERTIFIED OVER Q: {name}")
    print(f"  |U|={n}, |V|={m}, #cycles(Q)={len(cycQ)}, #cycles(P)={len(cycP)}")
    print(f"  det(I - Q) = {detIQ} = {float(detIQ):.8g}")
    print(f"  det(I - P) = {detIP} = {float(detIP):.8g}")
    print(f"  m_Q^inf = {[str(x) for x in mQ]}")
    print(f"  m_P^inf = {[str(x) for x in mP]}")
    print(f"  G_Q[:, {u_target}] = {[str(GQ[x][u_target]) for x in range(n)]}, sum = {col_sum} = {float(col_sum):.6f}")
    print(f"  v = G_Q^T (m_P^inf|_U - m_Q^inf):")
    for u in range(n):
        print(f"    v[{u}] = {v[u]} = {float(v[u]):+.10f}")
    print(f"  Total mass 1^T(m_P^inf|_U - m_Q^inf) = {sum(d)} = {float(sum(d)):+.10f}")
    print(f"  t_hi(Q) = {tQ}")
    print(f"  t_hi(P) = {tP}")
    print(f"  M0 = {M0_candidate} (10^{len(str(M0_candidate))-1}), eta_P = {eta_P}, eta_Q = {eta_Q}")
    print(f"  err_P(M0) <= {float(errP):.6e}  (eps={float(epsP):.3e}, p_I={float(pIP):.3e}, p_R={float(pRP):.3e})")
    print(f"  err_Q(M0) <= {float(errQ):.6e}  (eps={float(epsQ):.3e}, p_I={float(pIQ):.3e}, p_R={float(pRQ):.3e})")
    print(f"  col_sum * (err_P + err_Q) <= {float(total_err):.8e} < gap = {gap} = {float(gap):.8e}  [EXACT Q PASS!]")
    return mQ, mP, GQ, GP, detIQ, detIP, v


def main():
    # ------------------------------------------------------------------
    # 1. MAIN COUNTEREXAMPLE (Jewel 1B): 7-vertex symmetric 7-cycle
    # ------------------------------------------------------------------
    P1 = [[F(0)] * 7 for _ in range(7)]
    for i in range(5):
        P1[i][i + 1] = P1[i + 1][i] = F(1, 2)
    P1[0][0] = F(9, 20)
    P1[5][5] = F(12, 25)
    P1[6][6] = F(9, 10)
    P1[0][6] = P1[6][0] = F(3, 100)
    P1[5][6] = P1[6][5] = F(1, 50)

    # Choose super-clean rational eta_P, eta_Q and M0 = 10^27!
    # Check: cP = 1 + 7*65/(1/6250) = 1 + 455*6250 = 2,843,751 < 3*10^6
    # target = (3/1024) / (375/4) = 1/32000 = 3.125e-5
    # Take eta_P = 1 / 200_000_000_000 = 5e-12 => cP * eta_P = 1.422e-5 < 0.46 * target
    # cQ = 1 + 6*33/(1/400) = 1 + 198*400 = 79,201 < 8*10^4
    # Take eta_Q = 1 / 6_000_000_000 = 1.667e-10 => cQ * eta_Q = 1.320e-5 < 0.43 * target
    # At M0 = 10^27, 2*M0*eta_P^2 / (d_in^2 * (t_hi+1)) >= 2*10^27 * 2.5e-23 / (9 * 190) = 5e4 / 1710 > 29 (Wait: 2^{-29} ~ 2e-9, need 2^{-50}!)
    # So use M0 = 10^28: exponent >= 292 -> 2^{-292} ~ 10^{-88}!! Completely negligible!
    mQ1, mP1, GQ1, GP1, detIQ1, detIP1, v1 = verify_finite_M0_Q(
        "MAIN COUNTEREXAMPLE (7-vertex symmetric 7-cycle, homogeneous thr_M)",
        P1, 6, 10**28, F(1, 2 * 10**11), F(1, 6 * 10**9), 5
    )
    assert v1[5] == F(-3, 1024)
    # Also explicitly certify the sharper margin: col_sum*(err_P + err_Q) < (9/10)*(3/1024) => v[5]^(M)/M < -3/10240!
    col_sum1 = sum(GQ1[x][5] for x in range(6))
    assert col_sum1 == F(375, 4)
    tQ1 = find_and_verify_t_hi([[P1[i][j] for j in range(6)] for i in range(6)], GQ1)
    tP1 = find_and_verify_t_hi(P1, GP1)
    epsP1 = F(1, 2 * 10**11) + F(2, 10**28)
    epsQ1 = F(1, 6 * 10**9) + F(2, 10**28)
    errP1 = (F(1) + F(7 * 65, 1) / detIP1) * epsP1 + sum(
        F(2 * (tP1[y] + 1)) * exp_neg_upper_Q(F(2 * 10**28) * F(1, 2 * 10**11)**2 / F((sum(1 for z in range(7) if P1[z][x] > 0))**2 * (tP1[y] + 1)))
        for x in range(7) for y in range(7) if P1[y][x] > 0
    )
    errQ1 = (F(1) + F(6 * 33, 1) / detIQ1) * epsQ1 + sum(
        F(2 * (tQ1[y] + 1)) * exp_neg_upper_Q(F(2 * 10**28) * F(1, 6 * 10**9)**2 / F((sum(1 for z in range(6) if P1[z][x] > 0))**2 * (tQ1[y] + 1)))
        for x in range(6) for y in range(6) if P1[y][x] > 0
    )
    assert col_sum1 * (errP1 + errQ1) < F(9, 10) * F(3, 1024)

    # ------------------------------------------------------------------
    # 2. COROLLARY A: 7-vertex ZERO-SELF-LOOP reversible cycle (self-loop absorption of P1)
    # ------------------------------------------------------------------
    mu_tilde = [F(1) - P1[i][i] for i in range(7)]
    P_zsl7 = [[F(0) if i == j else P1[i][j] / (F(1) - P1[i][i]) for j in range(7)] for i in range(7)]
    for i in range(7):
        assert P_zsl7[i][i] == 0
        assert sum(P_zsl7[i]) <= 1
        for j in range(7):
            assert mu_tilde[i] * P_zsl7[i][j] == mu_tilde[j] * P_zsl7[j][i]
    Q_zsl7 = [[P_zsl7[i][j] for j in range(6)] for i in range(6)]
    L_Qzsl7 = [[F(1 if i == j else 0) - Q_zsl7[i][j] for j in range(6)] for i in range(6)]
    G_Qzsl7, _ = inv_det_Q(L_Qzsl7)
    d1 = [mP1[i] - mQ1[i] for i in range(6)]
    v_zsl7 = [sum(G_Qzsl7[x][u] * d1[x] for x in range(6)) for u in range(6)]
    assert v_zsl7[5] == (F(1) - P1[5][5]) * v1[5] == F(-39, 25600)
    print(f"============================================================")
    print(f"CERTIFIED OVER Q: COROLLARY A (7-vertex ZERO-SELF-LOOP reversible cycle)")
    print(f"  mu_tilde = {[str(x) for x in mu_tilde]}")
    print(f"  P_tilde nonzero edges:")
    for i in range(7):
        row_nz = [(j, str(P_zsl7[i][j])) for j in range(7) if P_zsl7[i][j] != 0]
        print(f"    row {i}: {row_nz}, k={1 - sum(P_zsl7[i])}")
    print(f"  v_tilde[5] = {v_zsl7[5]} = {float(v_zsl7[5]):+.10f}  [EXACT Q PASS!]")

    # ------------------------------------------------------------------
    # 3. COROLLARY B (Jewel 3): 11-vertex ZERO-SELF-LOOP STRICTLY SYMMETRIC (P=P^T), homogeneous thr_M!
    # ------------------------------------------------------------------
    P3 = [[F(0)] * 11 for _ in range(11)]
    for i in range(5):
        P3[i][i + 1] = P3[i + 1][i] = F(1, 2)
    eL = F(9, 40)
    P3[0][6] = P3[6][0] = eL
    P3[0][7] = P3[7][0] = eL
    P3[6][7] = P3[7][6] = F(1) - eL
    eR = F(6, 25)
    P3[5][8] = P3[8][5] = eR
    P3[5][9] = P3[9][5] = eR
    P3[8][9] = P3[9][8] = F(1) - eR
    P3[0][10] = P3[10][0] = F(1, 40)
    P3[5][10] = P3[10][5] = F(1, 50)
    for i in range(11):
        assert P3[i][i] == 0
    # Check constants for Jewel 3:
    # target ~ 1.88e-6; cP = 1 + 11*1025 / 0.00040935 ~ 2.755e7; cQ = 1 + 10*513 / 0.00042174 ~ 1.217e7
    # Take eta_P = 1 / (4 * 10^13) => cP * eta_P ~ 6.9e-7; eta_Q = 1 / (2 * 10^13) => cQ * eta_Q ~ 6.1e-7
    # Total ~ 1.30e-6 < 1.88e-6!
    # Exponent at M1 = 10^33: 2 * 10^33 / (16 * 10^26 * 16 * 250) = 2e7 / 64000 = 312 -> 2^{-312} ~ 10^{-94}!
    mQ3, mP3, GQ3, GP3, detIQ3, detIP3, v3 = verify_finite_M0_Q(
        "COROLLARY B (11-vertex ZERO-SELF-LOOP strictly symmetric P=P^T, homogeneous thr_M)",
        P3, 10, 10**33, F(1, 4 * 10**13), F(1, 2 * 10**13), 5
    )
    assert v3[5] == F(-15, 49696)

    # ------------------------------------------------------------------
    # 4. BONUS EXACT Q CHECK: Exact Path Formula B^(0, 5)_{ij} = G_{05} G_{ij} (2 - |i - j|) on Q1!
    # ------------------------------------------------------------------
    Q1 = [[P1[i][j] for j in range(6)] for i in range(6)]
    # Exact symbolic derivative dLambda_Q1 / dq_{0, 5} over Q:
    # dG = GQ1 (E_{05} + E_{50}) GQ1
    dG = [[GQ1[i][0] * GQ1[5][j] + GQ1[i][5] * GQ1[0][j] for j in range(6)] for i in range(6)]
    # 6-cycle weight linear in q_{05}: 2 * (1/2)^5 = 1/16, adj(GQ1) = det(GQ1)*(I - Q1) = (1/detIQ1)*(I - Q1)
    dLam = [[F(0)] * 6 for _ in range(6)]
    path_w = F(1, 32)  # (1/2)^5
    for i in range(6):
        for j in range(6):
            IQ_ij = (F(1) if i == j else F(0)) - Q1[i][j]
            dLam[i][j] += 2 * path_w * (F(1) / detIQ1) * IQ_ij
    for r in range(5):
        w = Q1[r][r + 1] * Q1[r + 1][r]
        dLam[r][r] += w * dG[r + 1][r + 1]
        dLam[r + 1][r + 1] += w * dG[r][r]
        dLam[r][r + 1] -= w * dG[r][r + 1]
        dLam[r + 1][r] -= w * dG[r][r + 1]
    # Compute B = GQ1 * dLam * GQ1
    tmp = [[sum(dLam[i][k] * GQ1[k][j] for k in range(6)) for j in range(6)] for i in range(6)]
    B05 = [[sum(GQ1[i][k] * tmp[k][j] for k in range(6)) for j in range(6)] for i in range(6)]
    for i in range(6):
        for j in range(6):
            expected = GQ1[0][5] * GQ1[i][j] * (2 - abs(i - j))
            assert B05[i][j] == expected, f"Mismatch at ({i},{j}): {B05[i][j]} vs {expected}"
    # Check {0, 5} quadratic form with a = (3, 2) (same ratio as P1[0,6]=3/100, P1[5,6]=2/100)!
    quad = 9 * B05[0][0] + 12 * B05[0][5] + 4 * B05[5][5]
    assert quad < 0
    print(f"============================================================")
    print(f"CERTIFIED OVER Q: EXACT PATH FORMULA B^(0,5)_{{ij}} = G_{{05}} G_{{ij}} (2 - |i - j|)")
    print(f"  All 36 entries match identically over Q! [EXACT Q PASS!]")
    print(f"  (3, 2) quadratic form on {{0, 5}}: a^T B^(0,5) a = {quad} = {float(quad):+.6f} < 0")
    print(f"\nALL EXACT RATIONAL CERTIFICATIONS PASSED WITH ZERO FLOATING-POINT RELIANCE!")


if __name__ == "__main__":
    main()

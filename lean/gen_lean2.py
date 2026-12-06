"""Second part of the Lean generator: GaoF5.lean, GaoF7.lean (F7 and the degree-13 member), GaoDerange.lean.
Called from gen_lean.py.  Every linear combination used in a Lean proof is first checked here with sympy."""
import sympy as sp

R_ = sp.Rational


def lc_ok(goal, combo):
    """goal = (lhs, rhs); combo = [(coef, (lhs, rhs)), ...]; checks goal.lhs - goal.rhs - sum coef*(lhs-rhs) == 0"""
    e = goal[0] - goal[1] - sum(c*(h[0] - h[1]) for c, h in combo)
    assert sp.expand(e) == 0, "linear combination wrong: %s" % sp.expand(e)


def main(L, HEAD, DET, write, taylor_rest):
    gen_F5(L, HEAD, DET, write, taylor_rest)
    gen_F7(L, HEAD, DET, write, taylor_rest)
    gen_derange(HEAD, write)


# =====================================================================================================  F5
def gen_F5(L, HEAD, DET, write, taylor_rest):
    w1, w2, gam, gp, t, b, u, A, B, C, h, z, u1, u2, j, k = sp.symbols("w1 w2 gam gp t b u A B C h z u1 u2 j k")
    X1 = (160*w1**3 - 60*w1**2 - 240*w1*w2 + 51*w1 + 60*w2)/29
    X2 = (60*w1**4 - 20*w1**3 - 120*w2**2 + 51*w2)/29
    X3 = (-48*w1**5 + 15*w1**4 + 240*w1**3*w2 - 17*w1**3 - 60*w1**2*w2 - 240*w1*w2**2 + 51*w1*w2 + 30*w2**2)/29
    S = [X1 + gam, X2 + gam*w1, X3 + gam*w2]
    eqA = gp + 160*t**3 - 240*b*t
    eqB = gp*t + 60*t**4 - 120*b**2
    eqC = gp*b - 240*b**2*t + 240*b*t**3 - 48*t**5
    tr = {w1: t + R_(1, 4), w2: b + R_(17, 80) + t/4, gam: gp/29}
    d = [29*(S[i].subs(tr, simultaneous=True) - (R_(23, 58), R_(1709, 9280), R_(1409, 37120))[i]) for i in range(3)]
    assert sp.expand(d[0] - eqA) == 0 and sp.expand(d[1] - d[0]/4 - eqB) == 0 and sp.expand(d[2] - d[1]/4 - R_(3, 20)*d[0] - eqC) == 0
    H = A + 80*t**3; K = C - 32*t**5 - A*t**2; U = (20*t**4 + A*t - B)/120
    R = sp.expand(K**2 - H**2*U)
    dR = sp.diff(R, t)
    rest = taylor_rest(R, t, h)
    M = H**2 + 480*t*K + 57600*t**2*U
    assert sp.expand(-120*dR - H*M) == 0
    Rlow = sp.expand(R + R_(128, 3)*t**10)
    assert sp.Poly(Rlow, t).degree() <= 9
    jac = sp.Matrix([eqA, eqB, eqC]).jacobian([gp, t, b])
    assert sp.expand(jac.det() - gp**2) == 0
    jl = [[L(jac[i, kk]) for kk in range(3)] for i in range(3)]
    # linear combinations used in fibre_iff (u = b - t^2)
    uu = b - t**2
    hA = (eqA, A); hB = (eqB, B); hC = (eqC, C)
    lc_ok((gp, H + 240*t*uu), [(1, hA)])
    lc_ok((uu**2, U), [(R_(-1, 120), hB), (t/120, hA)])
    lc_ok((H*uu, K), [(1, hC), (-b, hA)])
    h1 = (gp, H + 240*t*uu); h2 = (uu**2, U); h3 = (H*uu, K)
    lc_ok(hA, [(1, h1)])
    lc_ok(hB, [(t, h1), (-120, h2)])
    lc_ok(hC, [(b, h1), (1, h3)])
    lc_ok((R, 0), [(-(H*u + K), (H*u, K)), (H**2, (u**2, U))])
    # critical family
    Tz = {A: 80*(2 - 3*z), B: 60*(1 - 2*z**2), C: -48*(1 - 5*z + 5*z**2)}
    Rz = sp.Poly(sp.expand(R.subs(Tz)), t)
    qz, rem = sp.div(Rz, sp.Poly((t - 1)**3, t))
    assert rem.is_zero
    Qz = sp.expand(R_(-3, 128)*qz.as_expr())
    # boundary
    E = [sp.expand(sp.cancel(sp.expand(S[i].subs({w1: gam*u1, w2: gam**2*u2}, simultaneous=True))/gam**(i + 1))) for i in range(3)]
    m = R_(51, 29)
    E0 = [e_.subs(gam, 0) for e_ in E]
    assert sp.expand(E0[0] - (1 + m*u1)) == 0 and sp.expand(E0[1] - (u1 + m*u2)) == 0 and sp.expand(E0[2] - (-m*u1**3/3 + (1 + m*u1)*u2)) == 0
    doc = """
  PAPER STATEMENTS COVERED (Section 4, Lemma 4.1, Theorem B; Section 5, Theorem E; map F5 of Gao, arXiv 2608.00222v2, Sec. 8):
    * `translated_sweep`     the three translated sweep equations                                (Lemma 4.1, first display)
    * `sweep_jacobian`       their Jacobian determinant in (g',t,b) is g'^2                      (Lemma 4.1)
    * `fibre_iff`            (A,B,C)-equations  <->  g' = H + 240tu, u^2 = U, Hu = K, u = b-t^2  (Lemma 4.1, second part)
    * `R_of_fibre`, `fibre_of_root`   passage between fibre points and roots of R = K^2 - H^2 U  (Theorem B(1))
    * `R_taylor`             certifies that `Rr'` is the formal derivative of R
    * `R'_factor`            -120 R' = H (H^2 + 480 t K + 57600 t^2 U)                           (NEW identity of the hardening pass)
    * `g_sq`, `g_sq_on_fibre`  g'^2 = H^2 + 480 t K + 57600 t^2 U on the fibre                   (NEW)
    * `unramified_iff_simple`  at a fibre point with H != 0:  g' != 0  <->  R'(t) != 0           (NEW; closes the gap in B(2), E(2))
    * `double_root_at_HK`    H = K = 0 implies R = R' = 0
    * `R_leading`            R = -(128/3) t^10 + (degree <= 9 in t)
    * `weighted_homogeneity` weights (3,1,2) on (g',t,b) and (3,4,5) on (A,B,C)
    * `critical_image`, `critical_family`, `Q_at_one`   the family T(z), (t-1)^3 | R, Q(1) = -900(z-1)^3   (Theorem B(2))
    * `twist_E1..3`, `E_at_zero`, `theta_identity`, `boundary_converse`   boundary c = 0         (Theorem B(1), c = 0)
    * `specialisation`       120 R at (A,B,C) = (0,-60,-48) is -5120 (t^10 + 75 t^6 - 72 t^5 - 54)  (Theorem E(2))
    * `special_target`       the target with (A,B,C) = (0,-60,-48) has Y = (23/58, -17491/9280, -79231/37120)
  TRUST BOUNDARY.  F is any field of characteristic zero (the letter K is used for the polynomial K of the paper, here `Kk`).
  Not formalised: the map F5 as a polynomial map and its Jacobian 160/29, the stage inversion, the counting of roots,
  finiteness and flatness (Theorem B(2)), the discriminant factorisations, the counts at the algebraic targets (exact Python),
  and all of the Galois theory in Theorem E (discriminant square class, Frobenius types, Jordan, Chebotarev).
"""
    T = HEAD.format(title="GaoF5.lean  --  identities behind Lemma 4.1, Theorem B and Theorem E (the degree-ten map F5)", doc=doc, extra_imports="") \
        + "set_option linter.unusedSectionVars false\n" + DET + """
namespace GaoF5
variable {F : Type*} [Field F] [CharZero F]

def X1 (w1 w2 : F) : F := (160*w1^3 - 60*w1^2 - 240*w1*w2 + 51*w1 + 60*w2)/29
def X2 (w1 w2 : F) : F := (60*w1^4 - 20*w1^3 - 120*w2^2 + 51*w2)/29
def X3 (w1 w2 : F) : F := (-48*w1^5 + 15*w1^4 + 240*w1^3*w2 - 17*w1^3 - 60*w1^2*w2 - 240*w1*w2^2 + 51*w1*w2 + 30*w2^2)/29
/-- the sweep S = X + gamma (1, w1, w2) -/
def S1 (gam w1 w2 : F) : F := X1 w1 w2 + gam
def S2 (gam w1 w2 : F) : F := X2 w1 w2 + gam*w1
def S3 (gam w1 w2 : F) : F := X3 w1 w2 + gam*w2
def eqA (gp t b : F) : F := gp + 160*t^3 - 240*b*t
def eqB (gp t b : F) : F := gp*t + 60*t^4 - 120*b^2
def eqC (gp t b : F) : F := gp*b - 240*b^2*t + 240*b*t^3 - 48*t^5

/-- Lemma 4.1: with g' = 29 gamma, t = w1 - 1/4, b = w2 - 17/80 - t/4 and d = 29 (S - Y*), the quantities
    A = d1, B = d2 - d1/4, C = d3 - d2/4 - 3 d1/20 are the three displayed polynomials. -/
theorem translated_sweep (gp t b : F) :
    29*(S1 (gp/29) (t + 1/4) (b + 17/80 + t/4) - 23/58) = eqA gp t b ∧
    29*(S2 (gp/29) (t + 1/4) (b + 17/80 + t/4) - 1709/9280)
      - (29*(S1 (gp/29) (t + 1/4) (b + 17/80 + t/4) - 23/58))/4 = eqB gp t b ∧
    29*(S3 (gp/29) (t + 1/4) (b + 17/80 + t/4) - 1409/37120)
      - (29*(S2 (gp/29) (t + 1/4) (b + 17/80 + t/4) - 1709/9280))/4
      - 3/20*(29*(S1 (gp/29) (t + 1/4) (b + 17/80 + t/4) - 23/58)) = eqC gp t b := by
  unfold S1 S2 S3 X1 X2 X3 eqA eqB eqC
  refine ⟨by ring, by ring, by ring⟩

theorem sweep_jacobian (gp t b : F) :
    det3 (""" + ") (".join(jl[0]) + ")\n         (" + ") (".join(jl[1]) + ")\n         (" + ") (".join(jl[2]) + """) = gp^2 := by
  unfold det3; ring

def Hh (A t : F) : F := A + 80*t^3
def Kk (A C t : F) : F := C - 32*t^5 - A*t^2
def Uu (A B t : F) : F := (20*t^4 + A*t - B)/120
/-- R = K^2 - H^2 U -/
def Rr (A B C t : F) : F := (Kk A C t)^2 - (Hh A t)^2 * Uu A B t
def Rr' (A B C t : F) : F := """ + L(dR) + """
def Rrest (A B C t h : F) : F := """ + L(rest) + """
def Rlow (A B C t : F) : F := """ + L(Rlow) + """
def Mm (A B C t : F) : F := (Hh A t)^2 + 480*t*Kk A C t + 57600*t^2*Uu A B t

theorem R_taylor (A B C t h : F) : Rr A B C (t + h) = Rr A B C t + h * Rr' A B C t + h^2 * Rrest A B C t h := by
  unfold Rr Rr' Rrest Kk Hh Uu; ring

theorem R_leading (A B C t : F) : Rr A B C t = -128/3*t^10 + Rlow A B C t := by
  unfold Rr Rlow Kk Hh Uu; ring

/-- Lemma 4.1, second part (u = b - t^2). -/
theorem fibre_iff (A B C gp t b : F) :
    (eqA gp t b = A ∧ eqB gp t b = B ∧ eqC gp t b = C) ↔
      (gp = Hh A t + 240*t*(b - t^2) ∧ (b - t^2)^2 = Uu A B t ∧ Hh A t * (b - t^2) = Kk A C t) := by
  unfold eqA eqB eqC Hh Kk Uu
  constructor
  · rintro ⟨hA, hB, hC⟩
    refine ⟨by linear_combination hA, by linear_combination (-1/120 : F) * hB + (t/120) * hA, by linear_combination hC - b * hA⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linear_combination h1, by linear_combination t * h1 - 120 * h2, by linear_combination b * h1 + h3⟩

theorem R_of_fibre (A B C t u : F) (h2 : u^2 = Uu A B t) (h3 : Hh A t * u = Kk A C t) : Rr A B C t = 0 := by
  unfold Rr
  linear_combination (-(Hh A t * u + Kk A C t)) * h3 + (Hh A t)^2 * h2

theorem fibre_of_root (A B C t : F) (hH : Hh A t ≠ 0) (hR : Rr A B C t = 0) :
    (Kk A C t / Hh A t)^2 = Uu A B t ∧ Hh A t * (Kk A C t / Hh A t) = Kk A C t := by
  unfold Rr at hR
  refine ⟨?_, by field_simp⟩
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hH)]
  linear_combination hR

/-- NEW: the derivative of R is divisible by H. -/
theorem R'_factor (A B C t : F) : -120 * Rr' A B C t = Hh A t * Mm A B C t := by
  unfold Rr' Mm Hh Kk Uu; ring

/-- NEW: g'^2 in terms of M and the two fibre equations. -/
theorem g_sq (A B C t u : F) :
    (Hh A t + 240*t*u)^2 = Mm A B C t + 480*t*(Hh A t * u - Kk A C t) + 57600*t^2*(u^2 - Uu A B t) := by
  unfold Mm; ring

theorem g_sq_on_fibre (A B C t u : F) (h2 : u^2 = Uu A B t) (h3 : Hh A t * u = Kk A C t) :
    (Hh A t + 240*t*u)^2 = Mm A B C t := by
  rw [g_sq A B C t u, h2, h3]; ring

/-- NEW (closes the gap in Theorem B(2) and E(2)): at a fibre point with H != 0, g' != 0 iff t is a simple root of R. -/
theorem unramified_iff_simple (A B C t u : F) (hH : Hh A t ≠ 0) (h2 : u^2 = Uu A B t) (h3 : Hh A t * u = Kk A C t) :
    Hh A t + 240*t*u ≠ 0 ↔ Rr' A B C t ≠ 0 := by
  have hf := R'_factor A B C t
  rw [← g_sq_on_fibre A B C t u h2 h3] at hf
  constructor
  · intro hg h0
    rw [h0, mul_zero] at hf
    exact mul_ne_zero hH (pow_ne_zero 2 hg) hf.symm
  · intro hR hg
    rw [hg] at hf
    apply hR
    have : -120 * Rr' A B C t = 0 := by rw [hf]; ring
    have h120 : (-120 : F) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp this).resolve_left h120

theorem double_root_at_HK (A B C t : F) (hH : Hh A t = 0) (hK : Kk A C t = 0) :
    Rr A B C t = 0 ∧ Rr' A B C t = 0 := by
  constructor
  · unfold Rr; rw [hH, hK]; ring
  · have hf := R'_factor A B C t
    rw [hH, zero_mul] at hf
    have h120 : (-120 : F) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp hf).resolve_left h120

theorem weighted_homogeneity (lam gp t b : F) :
    eqA (lam^3*gp) (lam*t) (lam^2*b) = lam^3 * eqA gp t b ∧
    eqB (lam^3*gp) (lam*t) (lam^2*b) = lam^4 * eqB gp t b ∧
    eqC (lam^3*gp) (lam*t) (lam^2*b) = lam^5 * eqC gp t b := by
  unfold eqA eqB eqC; refine ⟨by ring, by ring, by ring⟩

/-! ### The critical family T(z) of Theorem B(2) -/
def Qz (z t : F) : F := """ + L(Qz) + """

theorem critical_image (z : F) :
    eqA 0 1 z = 80*(2 - 3*z) ∧ eqB 0 1 z = 60*(1 - 2*z^2) ∧ eqC 0 1 z = -48*(1 - 5*z + 5*z^2) ∧
    eqA 0 0 1 = (0 : F) ∧ eqB 0 0 1 = (-120 : F) ∧ eqC 0 0 1 = (0 : F) := by
  unfold eqA eqB eqC; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

theorem critical_family (z t : F) :
    Rr (80*(2 - 3*z)) (60*(1 - 2*z^2)) (-48*(1 - 5*z + 5*z^2)) t = -128/3 * (t - 1)^3 * Qz z t := by
  unfold Rr Kk Hh Uu Qz; ring

theorem Q_at_one (z : F) : Qz z 1 = -900*(z - 1)^3 := by unfold Qz; ring

theorem H_at_one (z : F) : Hh (80*(2 - 3*z)) 1 = 240*(1 - z) := by unfold Hh; ring

/-! ### The boundary c = 0, chart gamma = 0 (m = 51/29) -/
def E1 (gam u1 u2 : F) : F := """ + L(E[0]) + """
def E2 (gam u1 u2 : F) : F := """ + L(E[1]) + """
def E3 (gam u1 u2 : F) : F := """ + L(E[2]) + """

theorem twist_E1 (gam u1 u2 : F) : S1 gam (gam*u1) (gam^2*u2) = gam * E1 gam u1 u2 := by unfold S1 X1 E1; ring
theorem twist_E2 (gam u1 u2 : F) : S2 gam (gam*u1) (gam^2*u2) = gam^2 * E2 gam u1 u2 := by unfold S2 X2 E2; ring
theorem twist_E3 (gam u1 u2 : F) : S3 gam (gam*u1) (gam^2*u2) = gam^3 * E3 gam u1 u2 := by unfold S3 X3 E3; ring

theorem E_at_zero (u1 u2 : F) :
    E1 0 u1 u2 = 1 + 51/29*u1 ∧ E2 0 u1 u2 = u1 + 51/29*u2 ∧ E3 0 u1 u2 = -(51/29)/3*u1^3 + (1 + 51/29*u1)*u2 := by
  unfold E1 E2 E3; refine ⟨by ring, by ring, by ring⟩

/-- with h = j u1, k = j^2 u2:  v2 = j + m h, v3 = j h + m k, v4 = -m h^3/3 + v2 k  give  Theta = j^3 -/
theorem theta_identity (j h k : F) :
    (j + 51/29*h)^3 - 3*(51/29)*(j + 51/29*h)*(j*h + 51/29*k)
      + 3*(51/29)^2*(-(51/29)/3*h^3 + (j + 51/29*h)*k) = j^3 := by ring

/-- conversely j^3 = Theta together with the first two equations forces the third -/
theorem boundary_converse (j v2 v3 v4 h k : F)
    (hT : j^3 = v2^3 - 3*(51/29)*v2*v3 + 3*(51/29)^2*v4)
    (hv2 : v2 = j + 51/29*h) (hv3 : v3 = j*h + 51/29*k) :
    v4 = -(51/29)/3*h^3 + v2*k := by
  subst hv2; subst hv3
  linear_combination (-841/7803 : F) * hT

/-! ### Theorem E(2): the specialisation -/
theorem specialisation (t : F) : 120 * Rr 0 (-60) (-48) t = -5120 * (t^10 + 75*t^6 - 72*t^5 - 54) := by
  unfold Rr Kk Hh Uu; ring

theorem special_target :
    (29*((23/58 : F) - 23/58) = 0) ∧
    (29*((-17491/9280 : F) - 1709/9280) - (29*((23/58 : F) - 23/58))/4 = -60) ∧
    (29*((-79231/37120 : F) - 1409/37120) - (29*((-17491/9280 : F) - 1709/9280))/4 - 3/20*(29*((23/58 : F) - 23/58)) = -48) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end GaoF5

#print axioms GaoF5.translated_sweep
#print axioms GaoF5.sweep_jacobian
#print axioms GaoF5.R_taylor
#print axioms GaoF5.R_leading
#print axioms GaoF5.fibre_iff
#print axioms GaoF5.R_of_fibre
#print axioms GaoF5.fibre_of_root
#print axioms GaoF5.R'_factor
#print axioms GaoF5.g_sq
#print axioms GaoF5.g_sq_on_fibre
#print axioms GaoF5.unramified_iff_simple
#print axioms GaoF5.double_root_at_HK
#print axioms GaoF5.weighted_homogeneity
#print axioms GaoF5.critical_image
#print axioms GaoF5.critical_family
#print axioms GaoF5.Q_at_one
#print axioms GaoF5.twist_E1
#print axioms GaoF5.twist_E2
#print axioms GaoF5.twist_E3
#print axioms GaoF5.E_at_zero
#print axioms GaoF5.theta_identity
#print axioms GaoF5.boundary_converse
#print axioms GaoF5.specialisation
#print axioms GaoF5.special_target
"""
    write("GaoF5.lean", T)


# =====================================================================================================  F7 and degree 13
def gen_F7(L, HEAD, DET, write, taylor_rest):
    t, a, b, g, A, B, C, D, h, u1, u2, u3 = sp.symbols("t a b g A B C D h u1 u2 u3")
    G2 = a**2 + a + t*b + t**3; H3 = a + t**3 + t**2*b; H4 = b + t**4
    G3 = 2*t*G2 + H3; G4 = 3*t**2*G2 + H4
    JG = sp.Matrix([G2, G3, G4]).jacobian([t, a, b])
    X1 = sp.expand(-JG.det())
    Xs = sp.Symbol("X1s")          # X1 as an atom in the linear-combination checks
    S = [Xs + g, G2 + t*Xs + g*t, G3 + t**2*Xs + g*t**2, G4 + t**3*Xs + g*t**3]
    b0 = D - 3*B*t**2 + 2*A*t**3 - t**4
    a0 = C - 2*B*t + A*t**2 - t**3 - t**2*b0
    RY = a0**2 + a0 + t*b0 + t**3 + A*t - B
    h1, h2, h3, h4 = (S[0], A), (S[1], B), (S[2], C), (S[3], D)
    hb = (b, b0); ha = (a, a0); hg = (g, A - Xs); hR = (RY, 0)
    lc_ok(hb, [(1, h4), (-3*t**2, h2), (2*t**3, h1)])
    lc_ok(ha, [(1, h3), (-2*t, h2), (t**2, h1), (-t**2, hb)])
    lc_ok(hg, [(1, h1)])
    lc_ok(hR, [(1, h2), (-t, h1), (-(a + a0 + 1), ha), (-t, hb)])
    lc_ok(h1, [(1, hg)])
    lc_ok(h2, [(1, hR), (a + a0 + 1, ha), (t, hb), (t, hg)])
    lc_ok(h3, [(2*t, hR), (2*t*(a + a0 + 1) + 1, ha), (2*t**2 + t**2, hb), (t**2, hg)])
    lc_ok(h4, [(3*t**2, hR), (3*t**2*(a + a0 + 1), ha), (3*t**3 + 1, hb), (t**3, hg)])
    RYe = sp.expand(RY)
    dRY = sp.diff(RYe, t)
    rest = taylor_rest(RYe, t, h)
    Q2 = sp.expand((dRY - (t**4 + B*t**2 + D + A))/2)
    assert all(sp.Rational(c).q == 1 for c in sp.Poly(Q2, t, A, B, C, D).coeffs())
    RYlow = sp.expand(RYe - t**12)
    assert sp.Poly(RYlow, t).degree() <= 11
    gamY = sp.expand(A - X1.subs({a: a0, b: b0}, simultaneous=True))
    q, r = sp.div(sp.Poly(sp.expand(gamY - dRY), t), sp.Poly(RYe, t))
    assert r.is_zero
    cof = q.as_expr()
    Sx = [X1 + g, G2 + t*X1 + g*t, G3 + t**2*X1 + g*t**2, G4 + t**3*X1 + g*t**3]
    E = [sp.expand(sp.cancel(sp.expand(Sx[i].subs({t: g*u1, a: g**3*u2, b: g**4*u3}, simultaneous=True))/g**(i + 1))) for i in range(4)]
    E0 = [sp.expand(e_.subs(g, 0)) for e_ in E]
    assert E0 == [1, u1, sp.expand(u1**3 + u1**2 + u2), sp.expand(u1**4 + u1**3 + u3)], E0
    jl = [[L(JG[i, kk]) for kk in range(3)] for i in range(3)]
    wit = []
    for Yv in ((0, 0, 0, 0), (0, 0, -1, 0), (-9, 0, -1, 9)):
        pol = sp.expand(RYe.subs({A: Yv[0], B: Yv[1], C: Yv[2], D: Yv[3]}))
        cst, fl = sp.factor_list(pol, t)
        assert cst == 1
        prod = "*".join("(%s)%s" % (L(f_), "" if e_ == 1 else "^%d" % e_) for f_, e_ in fl)
        wit.append((Yv, prod, sorted([e_ for f_, e_ in fl for _i in range(sp.Poly(f_, t).degree())], reverse=True)))
    # ---- degree 13
    e, l, K, L0, uu, v, w, z, j, H, k, m = sp.symbols("e l K L0 u v w z j H k m")
    f13 = t**13 - 10*t**3 + 9*t**2
    G2d = f13 + t*e + l; G3d = 2*t*G2d + e; G4d = 3*t**2*G2d + l
    JGd = sp.Matrix([G2d, G3d, G4d]).jacobian([t, e, l])
    X1d = sp.expand(-JGd.det())
    assert sp.expand(X1d - (8*t**2*e + 8*t*l - e + 8*t**14 - 13*t**12 - 80*t**4 + 72*t**3 + 30*t**2 - 18*t)) == 0
    Sd = [Xs + g, G2d + t*Xs + g*t, G3d + t**2*Xs + g*t**2, G4d + t**3*Xs + g*t**3]
    e0 = K - 2*B*t + A*t**2; l0 = L0 - 3*B*t**2 + 2*A*t**3
    R13 = t**13 + (3*A - 10)*t**3 + (9 - 5*B)*t**2 + (A + K)*t + (L0 - B)
    d1, d2, d3, d4 = (Sd[0], A), (Sd[1], B), (Sd[2], K), (Sd[3], L0)
    hl = (l, l0); he = (e, e0); hRd = (R13, 0)
    lc_ok(hl, [(1, d4), (-3*t**2, d2), (2*t**3, d1)])
    lc_ok(he, [(1, d3), (-2*t, d2), (t**2, d1)])
    lc_ok(hRd, [(1, d2), (-t, d1), (-t, he), (-1, hl)])
    lc_ok(d2, [(1, hRd), (t, he), (1, hl), (t, hg)])
    lc_ok(d3, [(2*t, hRd), (2*t**2 + 1, he), (2*t, hl), (t**2, hg)])
    lc_ok(d4, [(3*t**2, hRd), (3*t**3, he), (3*t**2 + 1, hl), (t**3, hg)])
    gam13 = sp.expand(A - X1d.subs({e: e0, l: l0}, simultaneous=True))
    q13, r13 = sp.div(sp.Poly(sp.expand(gam13 - sp.diff(R13, t)), t), sp.Poly(sp.expand(R13), t))
    assert r13.is_zero
    cof13 = q13.as_expr()
    Rg = t**13 + uu*t**3 + v*t**2 + w*t + z
    rest13 = taylor_rest(Rg, t, h)
    Sdx = [X1d + g, G2d + t*X1d + g*t, G3d + t**2*X1d + g*t**2, G4d + t**3*X1d + g*t**3]
    hh, kk, mm = sp.symbols("hh kk mm")
    Ed = [sp.expand(sp.cancel(sp.expand(Sdx[i].subs({t: g*hh, e: g**3*kk, l: g**4*mm}, simultaneous=True))/g**(i + 1))) for i in range(4)]
    Ed0 = [sp.expand(e_.subs(g, 0)) for e_ in Ed]
    print("   degree-13 boundary chart E_i(0,h,k,m) =", Ed0)
    jld = [[L(JGd[i, kk_]) for kk_ in range(3)] for i in range(3)]
    doc = """
  PAPER STATEMENTS COVERED (Section 6, Theorem C; Section 7, Theorem D).  The sweep data of F7 and the triangular reduction are
  Gao's (arXiv 2608.00222v2, Thm 4.11, Prop. 4.13, Lemma 4.14, p. 29-30, Sec. 10); the degree-13 potential is the paper's.
   namespace GaoF7:
    * `X1_is_minus_det`     X1 = -det d(G2,G3,G4)/d(t,a,b) (partials entered by the generator)
    * `sweep_iff`           S(gamma,t,a,b) = Y  <->  b = b(t), a = a(t), gamma = Y1 - X1, R_Y(t) = 0      (Theorem C(1), c != 0)
    * `RY_taylor`           certifies that `RY'` is the formal derivative of R_Y;  `RY_monic`: R_Y = t^12 + (degree <= 11)
    * `gamma_congruence`    gamma(t) - R_Y'(t) = cofactor * R_Y(t), cofactor explicit                    (Gao Lemma 4.14 for F7)
    * `root_survives_iff_simple`
    * `char_two`            R_Y'(t) = t^4 + B t^2 + D + A + 2 * (integer polynomial)                      (Theorem C(3))
    * `twist_E1..4`, `E_at_zero`   the gamma = 0 chart: (p,q,r,s) = (j, j^2 u1, j^3(u1^3+u1^2+u2), j^4(u1^4+u1^3+u3))   (Theorem C(1), c = 0)
    * `witness_zero`, `witness_triple`, `witness_double`   factorisations of R_Y at Y = 0, (0,0,-1,0), (-9,0,-1,9)   (after Theorem C(2))
   namespace Deg13:
    * `X1_is_minus_det`, `sweep_iff` (with R = t^13 + (3A-10)t^3 + (9-5B)t^2 + (A+K)t + (L0-B)), `R_taylor`,
      `gamma_congruence`, `root_survives_iff_simple`, `Lambda` (13R - tR' = 10ut^3 + 11vt^2 + 12wt + 13z),
      `twist_E1..4`, `E_at_zero`, `boundary_disc` ((j-18H)^2 + 36(jH-9H^2) = j^2)                         (Theorem D)
  TRUST BOUNDARY.  All identities hold over an arbitrary commutative ring R (the data are integral).
  Not formalised: the stage (polynomiality of F7 and of the degree-13 map, their Jacobian determinants), the lifting dictionary
  (Gao Lemma 4.3), root counting, the Hensel certificates of Theorem C(2) and D (exact Python), the squarefreeness of the
  cofactors in the three rational witnesses, the 2-adic argument of Theorem C(3) beyond the displayed identity.
"""
    T = HEAD.format(title="GaoF7.lean  --  identities behind Theorem C (F7) and Theorem D (degree-13 member)", doc=doc, extra_imports="") \
        + "set_option linter.unusedSectionVars false\n" + DET + """
namespace GaoF7
variable {R : Type*} [CommRing R]

def G2 (t a b : R) : R := a^2 + a + t*b + t^3
def H3 (t a b : R) : R := a + t^3 + t^2*b
def H4 (t a b : R) : R := b + t^4
def G3 (t a b : R) : R := 2*t*G2 t a b + H3 t a b
def G4 (t a b : R) : R := 3*t^2*G2 t a b + H4 t a b
def X1 (t a b : R) : R := """ + L(X1) + """

theorem X1_is_minus_det (t a b : R) :
    X1 t a b = - det3 (""" + ") (".join(jl[0]) + ")\n         (" + ") (".join(jl[1]) + ")\n         (" + ") (".join(jl[2]) + """) := by
  unfold X1 det3; ring

/-- the sweep S = X + gamma (1, t, t^2, t^3), X_{i+1} = G_{i+1} + t^i X1 -/
def S1 (g t a b : R) : R := X1 t a b + g
def S2 (g t a b : R) : R := G2 t a b + t*X1 t a b + g*t
def S3 (g t a b : R) : R := G3 t a b + t^2*X1 t a b + g*t^2
def S4 (g t a b : R) : R := G4 t a b + t^3*X1 t a b + g*t^3
def bOf (A B C D t : R) : R := D - 3*B*t^2 + 2*A*t^3 - t^4
def aOf (A B C D t : R) : R := C - 2*B*t + A*t^2 - t^3 - t^2*bOf A B C D t
/-- the degree-twelve fibre polynomial R_Y (Gao, Sec. 10) -/
def RY (A B C D t : R) : R := (aOf A B C D t)^2 + aOf A B C D t + t*bOf A B C D t + t^3 + A*t - B
def RY' (A B C D t : R) : R := """ + L(dRY) + """
def RYrest (A B C D t h : R) : R := """ + L(rest) + """
def RYlow (A B C D t : R) : R := """ + L(RYlow) + """
def Q2 (A B C D t : R) : R := """ + L(Q2) + """
def cof (A B C D t : R) : R := """ + L(cof) + """

theorem RY_taylor (A B C D t h : R) :
    RY A B C D (t + h) = RY A B C D t + h * RY' A B C D t + h^2 * RYrest A B C D t h := by
  unfold RY RY' RYrest aOf bOf; ring

theorem RY_monic (A B C D t : R) : RY A B C D t = t^12 + RYlow A B C D t := by
  unfold RY RYlow aOf bOf; ring

/-- Theorem C(1), c != 0 (Gao, Prop. 4.13): the triangular reduction of the sweep equations. -/
theorem sweep_iff (A B C D g t a b : R) :
    (S1 g t a b = A ∧ S2 g t a b = B ∧ S3 g t a b = C ∧ S4 g t a b = D) ↔
      (b = bOf A B C D t ∧ a = aOf A B C D t ∧ g = A - X1 t a b ∧ RY A B C D t = 0) := by
  simp only [S1, S2, S3, S4, G3, G4, G2, H3, H4, RY, aOf, bOf]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hb : b = D - 3*B*t^2 + 2*A*t^3 - t^4 := by linear_combination h4 - 3*t^2*h2 + 2*t^3*h1
    have ha : a = C - 2*B*t + A*t^2 - t^3 - t^2*(D - 3*B*t^2 + 2*A*t^3 - t^4) := by
      linear_combination h3 - 2*t*h2 + t^2*h1 - t^2*hb
    refine ⟨hb, ha, by linear_combination h1, ?_⟩
    linear_combination h2 - t*h1
      - (a + (C - 2*B*t + A*t^2 - t^3 - t^2*(D - 3*B*t^2 + 2*A*t^3 - t^4)) + 1)*ha - t*hb
  · rintro ⟨hb, ha, hg, hR⟩
    refine ⟨by linear_combination hg, ?_, ?_, ?_⟩
    · linear_combination hR + (a + (C - 2*B*t + A*t^2 - t^3 - t^2*(D - 3*B*t^2 + 2*A*t^3 - t^4)) + 1)*ha + t*hb + t*hg
    · linear_combination 2*t*hR
        + (2*t*(a + (C - 2*B*t + A*t^2 - t^3 - t^2*(D - 3*B*t^2 + 2*A*t^3 - t^4)) + 1) + 1)*ha + 3*t^2*hb + t^2*hg
    · linear_combination 3*t^2*hR
        + 3*t^2*(a + (C - 2*B*t + A*t^2 - t^3 - t^2*(D - 3*B*t^2 + 2*A*t^3 - t^4)) + 1)*ha + (3*t^3 + 1)*hb + t^3*hg

/-- Gao's Lemma 4.14 for F7, with an explicit cofactor: gamma(t) = R_Y'(t) modulo R_Y(t). -/
theorem gamma_congruence (A B C D t : R) :
    (A - X1 t (aOf A B C D t) (bOf A B C D t)) - RY' A B C D t = cof A B C D t * RY A B C D t := by
  unfold X1 RY' cof RY aOf bOf; ring

/-- Theorem C(1): at a root of R_Y the sweep point has gamma != 0 exactly when the root is simple. -/
theorem root_survives_iff_simple (A B C D t : R) (hR : RY A B C D t = 0) :
    (A - X1 t (aOf A B C D t) (bOf A B C D t)) ≠ 0 ↔ RY' A B C D t ≠ 0 := by
  have h := gamma_congruence A B C D t
  rw [hR, mul_zero] at h
  have : A - X1 t (aOf A B C D t) (bOf A B C D t) = RY' A B C D t := by linear_combination h
  rw [this]

/-- Theorem C(3): the derivative of R_Y is t^4 + B t^2 + D + A modulo 2. -/
theorem char_two (A B C D t : R) : RY' A B C D t = t^4 + B*t^2 + D + A + 2 * Q2 A B C D t := by
  unfold RY' Q2; ring

/-! ### The boundary c = 0, chart gamma = 0 (weights 1, 3, 4) -/
def E1 (g u1 u2 u3 : R) : R := """ + L(E[0]) + """
def E2 (g u1 u2 u3 : R) : R := """ + L(E[1]) + """
def E3 (g u1 u2 u3 : R) : R := """ + L(E[2]) + """
def E4 (g u1 u2 u3 : R) : R := """ + L(E[3]) + """

theorem twist_E1 (g u1 u2 u3 : R) : S1 g (g*u1) (g^3*u2) (g^4*u3) = g * E1 g u1 u2 u3 := by
  unfold S1 X1 E1; ring
theorem twist_E2 (g u1 u2 u3 : R) : S2 g (g*u1) (g^3*u2) (g^4*u3) = g^2 * E2 g u1 u2 u3 := by
  unfold S2 G2 X1 E2; ring
theorem twist_E3 (g u1 u2 u3 : R) : S3 g (g*u1) (g^3*u2) (g^4*u3) = g^3 * E3 g u1 u2 u3 := by
  unfold S3 G3 G2 H3 X1 E3; ring
theorem twist_E4 (g u1 u2 u3 : R) : S4 g (g*u1) (g^3*u2) (g^4*u3) = g^4 * E4 g u1 u2 u3 := by
  unfold S4 G4 G2 H4 X1 E4; ring

theorem E_at_zero (u1 u2 u3 : R) :
    E1 0 u1 u2 u3 = 1 ∧ E2 0 u1 u2 u3 = u1 ∧ E3 0 u1 u2 u3 = u1^3 + u1^2 + u2 ∧ E4 0 u1 u2 u3 = u1^4 + u1^3 + u3 := by
  unfold E1 E2 E3 E4; refine ⟨by ring, by ring, by ring, by ring⟩

/-! ### Rational witnesses after Theorem C(2) (factorisations only; multiplicity patterns """ + ", ".join(str(w_[2]) for w_ in wit) + """) -/
theorem witness_zero (t : R) : RY 0 0 0 0 t = """ + wit[0][1] + """ := by
  unfold RY aOf bOf; ring
theorem witness_triple (t : R) : RY 0 0 (-1) 0 t = """ + wit[1][1] + """ := by
  unfold RY aOf bOf; ring
theorem witness_double (t : R) : RY (-9) 0 (-1) 9 t = """ + wit[2][1] + """ := by
  unfold RY aOf bOf; ring

end GaoF7

namespace Deg13
variable {R : Type*} [CommRing R]

def f13 (t : R) : R := t^13 - 10*t^3 + 9*t^2
def G2 (t e l : R) : R := f13 t + t*e + l
def G3 (t e l : R) : R := 2*t*G2 t e l + e
def G4 (t e l : R) : R := 3*t^2*G2 t e l + l
def X1 (t e l : R) : R := 8*t^2*e + 8*t*l - e + 8*t^14 - 13*t^12 - 80*t^4 + 72*t^3 + 30*t^2 - 18*t

theorem X1_is_minus_det (t e l : R) :
    X1 t e l = - det3 (""" + ") (".join(jld[0]) + ")\n         (" + ") (".join(jld[1]) + ")\n         (" + ") (".join(jld[2]) + """) := by
  unfold X1 det3; ring

def S1 (g t e l : R) : R := X1 t e l + g
def S2 (g t e l : R) : R := G2 t e l + t*X1 t e l + g*t
def S3 (g t e l : R) : R := G3 t e l + t^2*X1 t e l + g*t^2
def S4 (g t e l : R) : R := G4 t e l + t^3*X1 t e l + g*t^3
def eOf (A B K t : R) : R := K - 2*B*t + A*t^2
def lOf (A B L0 t : R) : R := L0 - 3*B*t^2 + 2*A*t^3
/-- the fibre polynomial R = t^13 + u t^3 + v t^2 + w t + z -/
def R13 (u v w z t : R) : R := t^13 + u*t^3 + v*t^2 + w*t + z
def R13' (u v w z t : R) : R := 13*t^12 + 3*u*t^2 + 2*v*t + w
def R13rest (u v w z t h : R) : R := """ + L(rest13) + """
def cof (A B K L0 t : R) : R := """ + L(cof13) + """

theorem R_taylor (u v w z t h : R) : R13 u v w z (t + h) = R13 u v w z t + h * R13' u v w z t + h^2 * R13rest u v w z t h := by
  unfold R13 R13' R13rest; ring

/-- Theorem D: the fibre reduction (an instance of Gao, Prop. 4.13, with the free potential f13 + t e + l). -/
theorem sweep_iff (A B K L0 g t e l : R) :
    (S1 g t e l = A ∧ S2 g t e l = B ∧ S3 g t e l = K ∧ S4 g t e l = L0) ↔
      (l = lOf A B L0 t ∧ e = eOf A B K t ∧ g = A - X1 t e l ∧ R13 (3*A - 10) (9 - 5*B) (A + K) (L0 - B) t = 0) := by
  simp only [S1, S2, S3, S4, G3, G4, G2, f13, R13, eOf, lOf]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hl : l = L0 - 3*B*t^2 + 2*A*t^3 := by linear_combination h4 - 3*t^2*h2 + 2*t^3*h1
    have he : e = K - 2*B*t + A*t^2 := by linear_combination h3 - 2*t*h2 + t^2*h1
    refine ⟨hl, he, by linear_combination h1, ?_⟩
    linear_combination h2 - t*h1 - t*he - hl
  · rintro ⟨hl, he, hg, hR⟩
    refine ⟨by linear_combination hg, ?_, ?_, ?_⟩
    · linear_combination hR + t*he + hl + t*hg
    · linear_combination 2*t*hR + (2*t^2 + 1)*he + 2*t*hl + t^2*hg
    · linear_combination 3*t^2*hR + 3*t^3*he + (3*t^2 + 1)*hl + t^3*hg

theorem gamma_congruence (A B K L0 t : R) :
    (A - X1 t (eOf A B K t) (lOf A B L0 t)) - R13' (3*A - 10) (9 - 5*B) (A + K) (L0 - B) t
      = cof A B K L0 t * R13 (3*A - 10) (9 - 5*B) (A + K) (L0 - B) t := by
  unfold X1 R13' cof R13 eOf lOf; ring

theorem root_survives_iff_simple (A B K L0 t : R) (hR : R13 (3*A - 10) (9 - 5*B) (A + K) (L0 - B) t = 0) :
    (A - X1 t (eOf A B K t) (lOf A B L0 t)) ≠ 0 ↔ R13' (3*A - 10) (9 - 5*B) (A + K) (L0 - B) t ≠ 0 := by
  have h := gamma_congruence A B K L0 t
  rw [hR, mul_zero] at h
  have : A - X1 t (eOf A B K t) (lOf A B L0 t) = R13' (3*A - 10) (9 - 5*B) (A + K) (L0 - B) t := by linear_combination h
  rw [this]

/-- Theorem D: 13 R - t R' has degree at most three. -/
theorem Lambda (u v w z t : R) : 13 * R13 u v w z t - t * R13' u v w z t = 10*u*t^3 + 11*v*t^2 + 12*w*t + 13*z := by
  unfold R13 R13'; ring

/-! ### boundary chart gamma = 0 of the degree-13 map (t = g h, e = g^3 k, l = g^4 m) -/
def E1 (g hh kk mm : R) : R := """ + L(Ed[0]) + """
def E2 (g hh kk mm : R) : R := """ + L(Ed[1]) + """
def E3 (g hh kk mm : R) : R := """ + L(Ed[2]) + """
def E4 (g hh kk mm : R) : R := """ + L(Ed[3]) + """

theorem twist_E1 (g hh kk mm : R) : S1 g (g*hh) (g^3*kk) (g^4*mm) = g * E1 g hh kk mm := by
  unfold S1 X1 E1; ring
theorem twist_E2 (g hh kk mm : R) : S2 g (g*hh) (g^3*kk) (g^4*mm) = g^2 * E2 g hh kk mm := by
  unfold S2 G2 f13 X1 E2; ring
theorem twist_E3 (g hh kk mm : R) : S3 g (g*hh) (g^3*kk) (g^4*mm) = g^3 * E3 g hh kk mm := by
  unfold S3 G3 G2 f13 X1 E3; ring
theorem twist_E4 (g hh kk mm : R) : S4 g (g*hh) (g^3*kk) (g^4*mm) = g^4 * E4 g hh kk mm := by
  unfold S4 G4 G2 f13 X1 E4; ring

theorem E_at_zero (hh kk mm : R) :
    E1 0 hh kk mm = """ + L(Ed0[0]) + """ ∧ E2 0 hh kk mm = """ + L(Ed0[1]) + """ ∧
    E3 0 hh kk mm = """ + L(Ed0[2]) + """ ∧ E4 0 hh kk mm = """ + L(Ed0[3]) + """ := by
  unfold E1 E2 E3 E4; refine ⟨by ring, by ring, by ring, by ring⟩

/-- with H = j h:  p = j - 18 H, q = j H - 9 H^2 give p^2 + 36 q = j^2 -/
theorem boundary_disc (j H : R) : (j - 18*H)^2 + 36*(j*H - 9*H^2) = j^2 := by ring

end Deg13

#print axioms GaoF7.X1_is_minus_det
#print axioms GaoF7.RY_taylor
#print axioms GaoF7.RY_monic
#print axioms GaoF7.sweep_iff
#print axioms GaoF7.gamma_congruence
#print axioms GaoF7.root_survives_iff_simple
#print axioms GaoF7.char_two
#print axioms GaoF7.twist_E1
#print axioms GaoF7.twist_E2
#print axioms GaoF7.twist_E3
#print axioms GaoF7.twist_E4
#print axioms GaoF7.E_at_zero
#print axioms GaoF7.witness_zero
#print axioms GaoF7.witness_triple
#print axioms GaoF7.witness_double
#print axioms Deg13.X1_is_minus_det
#print axioms Deg13.R_taylor
#print axioms Deg13.sweep_iff
#print axioms Deg13.gamma_congruence
#print axioms Deg13.root_survives_iff_simple
#print axioms Deg13.Lambda
#print axioms Deg13.twist_E1
#print axioms Deg13.twist_E2
#print axioms Deg13.twist_E3
#print axioms Deg13.twist_E4
#print axioms Deg13.E_at_zero
#print axioms Deg13.boundary_disc
"""
    write("GaoF7.lean", T)
    print("   F7 witnesses:", [(w_[0], w_[2]) for w_ in wit])


def gen_derange(HEAD, write):
    T = """/-
  GaoDerange.lean -- the derangement number used in Theorem E(2) of "Fibre cardinalities of Gao's Keller-type maps".
  Hardening pass, 6 December 2026.  No sorry, no native_decide, no new axioms.
  PAPER STATEMENT: D_10 = 1334961 is the number of derangements of ten letters and D_10/10! = 16481/44800.
  TRUST BOUNDARY: only this count; the Chebotarev density statement itself is not formalised.
-/
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Tactic.NormNum

theorem numDerangements_ten : numDerangements 10 = 1334961 := by
  simp [numDerangements]

/-- the number of fixed-point-free permutations of a ten-element set -/
theorem card_derangements_ten : Fintype.card (derangements (Fin 10)) = 1334961 := by
  rw [card_derangements_fin_eq_numDerangements]; exact numDerangements_ten

theorem derangement_density : (1334961 : ℚ) / (Nat.factorial 10 : ℚ) = 16481 / 44800 := by
  norm_num [Nat.factorial]

#print axioms numDerangements_ten
#print axioms card_derangements_ten
#print axioms derangement_density
"""
    write("GaoDerange.lean", T)

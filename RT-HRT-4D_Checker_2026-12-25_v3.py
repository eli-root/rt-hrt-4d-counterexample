"""
Checks the computed example in "A six-region cut of empty AdS4: statement and proof" (Section F).
Eli Root, December 24, 2026.  AI-written.  No human has checked it yet.

Run:    python RT-HRT-4D_Checker_2026-12-25_v3.py              (under a minute)
        python RT-HRT-4D_Checker_2026-12-25_v3.py 2048 96 8    (finer grid and larger range, to test convergence)
Needs:  Python 3 and numpy.

What it does
  Part 1  checks, in exact integer arithmetic, the finite table that proves the static (RT) inequality
              D = S(H13)+S(H14)+S(H23)+S(H24)+S(H34) - S(H12)-S(H3)-S(H4)-S(H134)-S(H234) >= 0.
  Part 2  solves the full nonlinear equations numerically for ten extremal surfaces in empty AdS4 and adds up D.
          Control: put the same six regions at one moment of time (tilt = 1). D must then be >= 0.
          Example: tilt them almost onto the light cone (tilt = 1e-8). D comes out negative.
          Second route: the leading-order formula of Section E, from a separate Fourier integral in y.

What it does not do
  It finds these extremal surfaces but does not search for others. That they give the HRT entropies is argued
  in Section F for this example, and in Section C for the small teeth of the main proof.
  The numbers have no certified error bounds. The grid is periodic in log r, so the teeth repeat far away
  (at 1e5 times the scale by default). The third argument moves the copies further out.

Conventions (as in the proof)
  Metric z^-2 (-dt^2 + dx^2 + dy^2 + dz^2), radius 1, areas without the factor 1/4G.
  u = t - x, v = t + x.  Each surface is a graph (u, v) over the half-plane (y, z), z > 0.
  Induced area density z^-2 F, F = sqrt(1 - p.q - c^2/4), p = grad u, q = grad v, c = p_y q_z - p_z q_y.
  Polar coordinates y = r cos(phi), z = r sin(phi), s = log r.  We store u/r and v/r on a grid in (s, phi).
"""
import sys
import numpy as np

_arg = sys.argv[1:] if __name__ == "__main__" else []
N_S = int(_arg[0]) if len(_arg) > 0 else 1024          # points in s (Fourier)
N_PHI = int(_arg[1]) if len(_arg) > 1 else 64          # points in phi (Chebyshev), even
S_MAX = float(_arg[2]) if len(_arg) > 2 else 6.0       # range |s| < S_MAX


# ---------------------------------------------------------------- Part 1: the static inequality
PLUS = ["H13", "H14", "H23", "H24", "H34"]
MINUS = ["H12", "H3", "H4", "H134", "H234"]
TABLE = [0, 8, 8, 9, 16, 24, 24, 25,  16, 24, 24, 25, 17, 25, 25, 27,
         8, 24, 24, 25, 24, 26, 25, 27,  24, 25, 28, 29, 25, 27, 29, 31]


def static_inequality_holds():
    """Contraction map: flipping one input bit flips one output bit, and each region maps to itself."""
    flips = all(bin(TABLE[m] ^ TABLE[m | w]).count("1") == 1
                for m in range(32) for w in (1, 2, 4, 8, 16) if not m & w)
    mask = lambda terms, region: sum(1 << i for i, t in enumerate(terms) if region in t)
    ends = all(TABLE[mask(PLUS, a)] == mask(MINUS, a) for a in "OH1234")
    return flips and ends


# ---------------------------------------------------------------- Part 2: grid and derivatives
def chebyshev(n):
    """Points x_j = cos(pi j/n), differentiation matrix and Clenshaw-Curtis weights (n even)."""
    j = np.arange(n + 1)
    x = np.cos(np.pi * j / n)
    c = np.where((j == 0) | (j == n), 2.0, 1.0) * (-1.0) ** j
    dx = x[:, None] - x[None, :]
    d = np.outer(c, 1 / c) / (dx + np.eye(n + 1))
    d -= np.diag(d.sum(axis=1))
    k = np.arange(1, n // 2 + 1)
    b = np.where(k == n // 2, 1.0, 2.0)
    w = 1 - (b / (4.0 * k ** 2 - 1) * np.cos(2 * np.pi * np.outer(j, k) / n)).sum(axis=1)
    return x, d, w * np.where((j == 0) | (j == n), 1.0, 2.0) / n


s = -S_MAX + 2 * S_MAX * np.arange(N_S) / N_S
ds = s[1] - s[0]
x_, D_, w_ = chebyshev(N_PHI)
phi, D_PHI, W_PHI = (1 - x_) * np.pi / 2, -2 / np.pi * D_, w_ * np.pi / 2       # phi runs from 0 to pi
sin, cos = np.sin(phi), np.cos(phi)
k_s = 2 * np.pi * np.fft.rfftfreq(N_S, ds)
ik = 1j * k_s
ik[-1] = 0

d_s = lambda f: np.fft.irfft(ik[:, None] * np.fft.rfft(f, axis=0), n=N_S, axis=0)
d_phi = lambda f: f @ D_PHI.T
gradient = lambda f: (d_s(f) + f, d_phi(f))                   # gradient of r f, in the frame (r, phi)

# Linear operator L f = f_ss - f + f_phiphi - 2 cot(phi) f_phi, times sin(phi), one matrix per Fourier mode,
# with f prescribed at phi = 0 (the edge at y > 0) and phi = pi (the edge at y < 0).
_A = np.diag(sin) @ (D_PHI @ D_PHI - np.eye(N_PHI + 1)) - 2 * np.diag(cos) @ D_PHI
_A = _A[None] - k_s[:, None, None] ** 2 * np.diag(sin)[None]
_A[:, [0, -1], :] = 0
_A[:, 0, 0] = _A[:, -1, -1] = 1
_A_INV = np.linalg.inv(_A)


def solve_linear(source, edge_right, edge_left):
    rhs = source * sin
    rhs[:, 0], rhs[:, -1] = edge_right, edge_left
    return np.fft.irfft(np.einsum("kij,kj->ki", _A_INV, np.fft.rfft(rhs, axis=0)), n=N_S, axis=0)


# ---------------------------------------------------------------- the extremal surfaces
def area_function(p, q):
    c = p[0] * q[1] - p[1] * q[0]
    e = -(p[0] * q[0] + p[1] * q[1]) - c * c / 4
    return e, c, np.sqrt(1 + e)


def nonlinear_source(u, v):
    """The equations are div[z^-2 (p + c/2 (-p_phi, p_r)) / F] = 0 and div[z^-2 (q + c/2 (q_phi, -q_r)) / F] = 0.
    Returns minus everything in them beyond the linear operator L."""
    p, q = gradient(u), gradient(v)
    e, c, F = area_function(p, q)
    a, b = -e / (F * (1 + F)), c / (2 * F)                    # a = 1/F - 1, without cancellation
    cot = np.zeros_like(sin)
    cot[1:-1] = cos[1:-1] / sin[1:-1]
    div = lambda m: d_s(m[0]) - m[0] + d_phi(m[1]) - 2 * cot * m[1]
    return (-div((a * p[0] - b * p[1], a * p[1] + b * p[0])),
            -div((a * q[0] + b * q[1], a * q[1] - b * q[0])))


def extremal_surface(edge_u, edge_v):
    """edge = (values at y > 0, values at y < 0), divided by |y|. Fixed-point iteration from the linear solution."""
    zero = np.zeros((N_S, N_PHI + 1))
    u0, v0 = solve_linear(zero, *edge_u), solve_linear(zero, *edge_v)
    scale = max(abs(u0).max(), abs(v0).max(), 1e-300)
    du = dv = zero
    for _ in range(60):
        su, sv = nonlinear_source(u0 + du, v0 + dv)
        nu, nv = solve_linear(su, 0, 0), solve_linear(sv, 0, 0)
        change = max(abs(nu - du).max(), abs(nv - dv).max())
        du, dv = nu, nv
        if change < 1e-14 * scale:
            return u0 + du, v0 + dv
    raise RuntimeError("no convergence")


# ---------------------------------------------------------------- the regions and the signed sum
bump = lambda a: np.where(abs(a) < 1, np.exp(-1 / np.where(abs(a) < 1, 1 - a * a, 1)), 0.0)
near, far = bump((s + 0.32) / 0.3), bump((s - 0.32) / 0.3)    # tooth shapes / (h |y|)
none = np.zeros(N_S)


def edge(region, h, tilt):
    """Edge of a region that contains H and not O: (u, v) = (tilt A - C, tilt C - A).
    A = teeth 1, 2 (at y < 0) that are left out, C = teeth 3, 4 (at y > 0) that are included."""
    A = h * (near * ("1" not in region) + far * ("2" not in region))
    C = h * (near * ("3" in region) + far * ("4" in region))
    return (-C, tilt * A), (tilt * C, -A)                     # each as (values at y > 0, values at y < 0)


def delta(h, tilt):
    """D, and the largest slope |grad t| over the ten surfaces."""
    signed, slope = np.zeros((N_S, N_PHI + 1)), 0.0
    for sign, terms in ((+1, PLUS), (-1, MINUS)):
        for region in terms:
            u, v = extremal_surface(*edge(region, h, tilt))
            p, q = gradient(u), gradient(v)
            e, _, F = area_function(p, q)
            signed += sign * e / (1 + F)                      # F - 1; the five +1 and five -1 cancel
            slope = max(slope, np.hypot(p[0] + q[0], p[1] + q[1]).max() / 2)
    # The area is the integral of F / sin(phi)^2 ds dphi. In the signed sum the integrand is finite at the edge,
    # so no cutoff is left. Its value at the two ends is half the second derivative of the numerator.
    f = signed.sum(axis=0) * ds
    g = np.empty_like(f)
    g[1:-1] = f[1:-1] / sin[1:-1] ** 2
    g[[0, -1]] = (D_PHI @ D_PHI @ f)[[0, -1]] / 2
    return (g * W_PHI).sum(), slope


# ---------------------------------------------------------------- second route: leading order
def leading_order_integrals(n=2 ** 15, length=80.0, n_z=200):
    """J = int z^-2 (a1.a2)(c3.c4) dy dz and P = -int z^-2 (a1.a2 + c3.c4) dy dz, where a1, a2, c3, c4 are the
    gradients of the linear fields. Mode k of the linear field is (1 + |k| z) exp(-|k| z)."""
    y = (np.arange(n) - n // 2) * length / n
    log_y = np.log(np.maximum(abs(y), 1e-9))
    shapes = [abs(y) * bump((log_y - c) / 0.3) * side for side in (y < 0, y > 0) for c in (-0.32, 0.32)]
    modes = [np.fft.rfft(f) for f in shapes]
    k = 2 * np.pi * np.fft.rfftfreq(n, length / n)
    x, w = np.polynomial.legendre.leggauss(n_z)
    lo, hi = np.log(1e-5), np.log(30.0)
    J = P = 0.0
    for z, wz in zip(np.exp(lo + (x + 1) * (hi - lo) / 2), w * (hi - lo) / 2):
        decay = np.exp(-k * z)
        g = [(np.fft.irfft(1j * k * (1 + k * z) * decay * f, n=n), np.fft.irfft(-k * k * z * decay * f, n=n))
             for f in modes]
        aa = g[0][0] * g[1][0] + g[0][1] * g[1][1]
        cc = g[2][0] * g[3][0] + g[2][1] * g[3][1]
        J += wz / z * (aa * cc).sum() * length / n             # dz = z d(log z)
        P -= wz / z * (aa + cc).sum() * length / n
    return J, P


if __name__ == "__main__":
    print("Part 1. Static inequality D >= 0, finite table:", "holds" if static_inequality_holds() else "FAILS")
    print("Part 2. D for empty AdS4, grid %d x %d" % (N_S, N_PHI))
    J, P = leading_order_integrals()
    print("%6s %7s %12s %15s %11s %7s" % ("h", "tilt", "D", "leading order", "Section F", "slope"))
    for h, tilt, printed in ((0.3, 1.0, 9.6e-2), (0.2, 1e-8, -9.52e-10), (0.3, 1e-8, -6.06e-9), (0.5, 1e-8, -5.15e-8)):
        d, slope = delta(h, tilt)
        note = "control, " if tilt == 1 else ""
        print("%6g %7g %12.3e %15.3e %11.2e %7.2f   %s" % (
            h, tilt, d, -h ** 4 * J / 2 + tilt * h ** 2 * P, printed, slope,
            note + ("D < 0: violation" if d < 0 else "D >= 0: inequality holds")))
    print("slope = largest |grad t| on the ten surfaces. Below 1, each surface lies on a spacelike slice t = t(y, z).")

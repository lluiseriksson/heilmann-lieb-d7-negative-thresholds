import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from pathlib import Path

OUT = Path(__file__).resolve().parent.parent / 'paper'
OUT.mkdir(parents=True, exist_ok=True)

def u2_u3(a):
    a = np.asarray(a, dtype=float)
    a = a - np.mean(a)
    p2 = np.sum(a**2)
    if p2 < 1e-18: return 0.0, 0.0
    a = a / np.sqrt(p2)
    p3, p4, p6 = np.sum(a**3), np.sum(a**4), np.sum(a**6)
    return (31.0 - 42.0*p4)/98.0, (75.0 - 360.0*p4 - 124.0*p3**2 + 420.0*p6)/2058.0

# Figure 1: Exact R_7 Feasible Region and Certified Polynomial Envelope E_7
rng = np.random.default_rng(2026)
samples = []
for _ in range(4000):
    samples.append(u2_u3(rng.normal(size=7)))
for mults in [(5,1,1), (4,2,1), (3,3,1), (3,2,2)]:
    m1, m2, m3 = mults
    for t in np.linspace(-6, 6, 400):
        v3 = -(m1 + m2*t)/m3
        samples.append(u2_u3([1.0]*m1 + [t]*m2 + [v3]*m3))
samples = np.array(samples)

u2_g = np.linspace(0.0, 0.25, 400)
L_g = np.maximum(0.0, (5*u2_g - 1)*(1 - 2*u2_g)/9.0)
U_ex = (6*u2_g - 1 + np.maximum(0.0, 1 - 4*u2_g)**1.5)/36.0
U_g = u2_g**2 * (3 + 4*u2_g)/18.0

fig, ax = plt.subplots(figsize=(6.4, 4.2))
ax.fill_between(u2_g, L_g, U_g, color='#e6f2ff', alpha=0.85, label=r'Certified polynomial envelope $\mathcal{E}_7$')
ax.scatter(samples[:,0], samples[:,1], s=4, alpha=0.35, color='#336699', label=r'Sampled $\mathcal{R}_7$ ($d=7$ traceless spectra)')
ax.plot(u2_g, U_g, color='#cc2222', lw=2.0, label=r'Upper polynomial $U_7(u_2) = \frac{1}{18} u_2^2(3+4u_2)$')
ax.plot(u2_g, U_ex, color='#880000', lw=1.2, ls='--', label=r'Exact $(3,3,1)$ boundary $\frac{6u_2-1+(1-4u_2)^{3/2}}{36}$')
ax.plot(u2_g, L_g, color='#118833', lw=2.0, label=r'Lower boundary $\max(0, \frac{1}{9}(5u_2-1)(1-2u_2))$')
for name, pt, off in [(r'$P_1(0,0)$', (0,0), (0.008, 0.0005)), (r'$P_2(\frac{1}{5},0)$', (0.2,0), (-0.015, 0.0008)), (r'$P_3(\frac{1}{4},\frac{1}{72})$', (0.25, 1/72), (-0.055, -0.0005))]:
    ax.scatter([pt[0]], [pt[1]], color='black', s=35, zorder=5)
    ax.annotate(name, pt, xytext=(pt[0]+off[0], pt[1]+off[1]), fontsize=9)
ax.set_xlabel(r'Normalized quadratic matching ratio $u_2(A) = M_2(A)/M_1(A)^2$')
ax.set_ylabel(r'Normalized cubic matching ratio $u_3(A) = M_3(A)/M_1(A)^3$')
ax.set_title(r'Exact Feasible Matching Region $\mathcal{R}_7$ and Certified Envelope $\mathcal{E}_7$ ($d=7$)')
ax.set_xlim(-0.005, 0.26)
ax.set_ylim(-0.0005, 0.015)
ax.legend(loc='upper left', fontsize=7.5, framealpha=0.92)
ax.grid(alpha=0.25)
fig.tight_layout()
fig.savefig(OUT / 'fig_r7_envelope.pdf')
plt.close(fig)

# Figure 2: All-nu >= -3/4 Cubic Discriminant Closure Corridor (nu = -3/4, 0, 1)
fig, ax = plt.subplots(figsize=(6.4, 4.2))
P_g = np.linspace(0.0, 5.0/16.0, 400)
t_g = np.sqrt(np.maximum(0.0, 1.0 - 3.0*P_g))
Q_max = (1 - t_g)**2 * (1 + 2*t_g) / 27.0
Q_min = np.maximum(0.0, (1 + t_g)**2 * (1 - 2*t_g) / 27.0)
ax.fill_between(P_g, Q_min, Q_max, color='#dff0ff', alpha=0.9, label=r'Real-rooted cubic region $[Q_{\min}(P), Q_{\max}(P)]$')
ax.plot(P_g, Q_max, color='#114488', lw=1.6)
ax.plot(P_g, Q_min, color='#114488', lw=1.6)

for nu, col, lbl in [(-0.75, '#cc2222', r'$\nu = \nu_*(7) = -3/4$'), (0.0, '#118833', r'$\nu = 0$ (boundary)'), (1.0, '#8844aa', r'$\nu = 1$ (Haar $U(7)$)')]:
    r = (7.0 + nu)/(6.0 + nu)
    fac = (6.0 + nu)/(5.0 + nu)
    P_max_nu = 21.0/80.0 * r
    P_nu = np.linspace(0.0, P_max_nu, 300)
    Q_hi = (5.0/81.0) * fac * P_nu**2 * (3.0 + (80.0/(21.0*r))*P_nu)
    alpha = (5.0/21.0) * P_nu / r
    Q_lo = np.where(alpha <= 0.05, 0.0, (441.0/5.0) * (r**2 * fac) * np.maximum(0.0, (20.0*alpha - 1.0)*(1.0 - 8.0*alpha)/648.0))
    ax.plot(P_nu, Q_hi, color=col, lw=1.8, label=lbl + r' ($Q_{\mathrm{hi}}, Q_{\mathrm{lo}}$)')
    ax.plot(P_nu, Q_lo, color=col, lw=1.4, ls='--')

ax.scatter([1/4], [0], color='black', s=35, zorder=5)
ax.annotate(r'$P_2 \times P_3$ at $\nu=-3/4$ ($\Delta_3=0$)', (1/4, 0), xytext=(0.155, 0.0022),
            arrowprops=dict(arrowstyle='->', lw=0.8), fontsize=8.5)
ax.set_xlabel(r'Rescaled quadratic invariant $P = \frac{21}{5}\frac{7+\nu}{6+\nu}u_2(A)u_2(B)$')
ax.set_ylabel(r'Rescaled cubic invariant $Q = \frac{441}{5}\frac{(7+\nu)^2}{(6+\nu)(5+\nu)}u_3(A)u_3(B)$')
ax.set_title(r'Universal $d=7$ Cubic Discriminant Closure for All $\nu \geq -3/4$')
ax.set_xlim(0.0, 0.32)
ax.set_ylim(-0.0008, 0.025)
ax.legend(loc='upper left', fontsize=7.5, framealpha=0.92)
ax.grid(alpha=0.25)
fig.tight_layout()
fig.savefig(OUT / 'fig_cubic_closure_nu.pdf')
plt.close(fig)
print('Generated figures in', OUT)

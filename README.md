# Heilmann–Lieb Finite Free Commutators at Dimension 7 & Negative Critical Thresholds (`ARR-2026-6TTXG0YYT88RV8QR`)

Formal Lean 4.36.0 (`Init`-only) and zero-float exact-$\mathbb{Q}$ SymPy verification suite accompanying:

> **Exact Odd-Dimension Negative Thresholds, Universal Second-Variation Strata Reduction, and Complete Resolution of Finite Free Commutator Real-Rootedness at Dimension Seven**
> Lluis Eriksson (AIRR.SCIENCE `ARR-2026-6TTXG0YYT88RV8QR`, 2026-12-09)

## Key Verified Results
1. **Universal $k \le 4$ Moment Reduction ($d \ge 6$):** Lagrange + splitting + glued second-variation theorem eliminating $k \ge 5$ distinct coordinates for both extremizers of $p_6(a)$ on fixed $(p_1, p_2, p_3, p_4)$ slices.
2. **Exact $d = 7$ Moment Envelope $\mathcal{E}_7$:** Certified via $26$ univariate integer Gram matrices ($D=2$, exact Sylvester leading principal minors) and $3$ bivariate Putinar block Gram pairs (`deg3211_U`, `3211_L`, `3211_U` up to $10\times 10 + 7\times 7$).
3. **Sharp Negative Odd-Dimension Thresholds & Complete $d=7$ Closure:** $\nu_*(5) = -8/7$, $\nu_*(7) = -3/4$, proving real-rootedness of $q_{A,B}^{(\nu)}(y)$ for all $\nu \ge -3/4$ (including Haar $U(7)$, Haar $O(7)$, $\nu = 0$, and all non-integer $\nu \in (0, 1)$) with sharpness at $P_2 \times P_3$.

## Verification
```bash
# 1. Standalone zero-import Lean 4.36.0 (0 sorry, -DwarningAsError=true)
lean -DwarningAsError=true lean/HeilmannLiebD7.lean

# 2. Zero-float AST-audited exact-Q verifier & pytest
python src/verify_hl_d7_exact.py
pytest -q -W error tests/test_hl_d7_exact.py
```

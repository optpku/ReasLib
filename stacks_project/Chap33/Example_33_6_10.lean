/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced.PthPowerHypersurface
import StacksCheckRecall

@[expose] public section

open CategoryTheory

variable (p : ℕ) [Fact p.Prime]

/- Companion check: the original rational-function-plane hypersurface is a variety over its
coefficient field. -/

variable (L : Type) [Field L]
  [Algebra
    (MvPolynomial.PthPowerHypersurface.RationalFunctionPlane.BaseField p) L]

/- Example 33.6.10: let `k = 𝔽_p(s, t)` and let `X` be the variety
`Spec(k[X, Y] / (1 + s X^p + t Y^p))`. For every field extension `L / k` in which both `s` and
`t` have p-th roots, the scheme-theoretic base change `X_L` is not reduced. -/


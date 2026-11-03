/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.IdealPower.Quotient
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory
open AlgebraicGeometry.Scheme

universe u

/- Lemma 30.20.4: for a coherent sheaf on a scheme proper over a Noetherian affine base,
one exponent simultaneously controls kernels and stabilizes quotient-cohomology images,
and the quotient-cohomology inverse system satisfies the Mittag-Leffler condition. -/

/- Lemma 30.20.4 (1): let `A` be a Noetherian ring, `I ⊂ A` an ideal, `f : X ⟶ Spec A`
proper, and `F` coherent on `X`. Then for every `p` there is some `c` such that
`Ker(H^p(X, F) ⟶ H^p(X, F / I^n F)) ≤ I^(n-c) H^p(X, F)` for all `n ≥ c`. -/

/- Lemma 30.20.4 (2): under the same hypotheses, the inverse system
`n ↦ H^p(X, F / I^n F)` satisfies the Mittag-Leffler condition. -/

/- Lemma 30.20.4 (3): under the same hypotheses, some `c` makes
`Im(H^p(F / I^k F) ⟶ H^p(F / I^n F)) = Im(H^p(F) ⟶ H^p(F / I^n F))`
for all `k ≥ n + c`. -/


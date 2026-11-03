/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber.FrobeniusShear

/-!
# A versal predeformation quotient that fails Schlessinger's condition (S2)

The explicit Frobenius shear over the square subfield of `F₂(t)` generates a finite
nontrivial dual-number automorphism subgroup fixing epsilon. Its orbit quotient
has a smooth versal presentation, bijective differential on derivation orbits, and
tangent space described by orbit classes, but does not satisfy (S2).

The operator-authorized local erratum restricts the general orbit-bijectivity
claim to subgroups whose infinitesimal scaling coefficients are all one; the
explicit shear satisfies this condition. The original source remains unchanged.
-/

@[expose] public section

open CategoryTheory

/- Example 90.15.3: the explicit Frobenius shear quotient realizes the counterexample,
with the operator-authorized scaling correction and the smoothness and tangent-quotient
clauses retained. -/


/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.HilbertPolynomial.Operations
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace

/- Exercise 111.45.2 (1): In Situation 111.45.1, if `P(t)` is the Hilbert polynomial of
`ℱ`, then the Hilbert polynomial of `ℱ(-13)` is `t ↦ P(t - 13)`. -/

/- Exercise 111.45.2 (2): In Situation 111.45.1, if `P₁` and `P₂` are the Hilbert
polynomials of `ℱ₁` and `ℱ₂`, then the Hilbert polynomial of `ℱ₁ ⊕ ℱ₂` is `P₁ + P₂`. -/

/- Exercise 111.45.2 (3): In Situation 111.45.1, if `P₁` and `P₂` are the Hilbert
polynomials of `ℱ₁` and `ℱ₂` and `ℱ` is the kernel of a surjective map `ℱ₁ ⟶ ℱ₂`,
then the Hilbert polynomial of `ℱ` is `P₁ - P₂`. -/

end AlgebraicGeometry.ProjectiveSpace

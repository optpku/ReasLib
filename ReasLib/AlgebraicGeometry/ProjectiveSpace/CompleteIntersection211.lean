/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.IdealClosure
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic

/-!
# Type (2, 11) complete-intersection curves in standard P^3

This module owns the explicit homogeneous generators `X 0 * X 3 - X 1 * X 2` and
`X 0 ^ 11 + X 1 ^ 11 + X 2 ^ 11 + X 3 ^ 11`, the associated `Proj` curve, its
closed immersion into `ProjectiveSpace.scheme k 3`, and the structure morphism
to `Spec k`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.CompleteIntersection211

/-- The Segre quadric `MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2`
in `k[X_0, X_1, X_2, X_3]`. -/
def segreQuadric (k : Type u) [Field k] : MvPolynomial (Fin (3 + 1)) k :=
  MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2

/-- The degree-11 Fermat form
`MvPolynomial.X 0 ^ 11 + MvPolynomial.X 1 ^ 11 + MvPolynomial.X 2 ^ 11 + MvPolynomial.X 3 ^ 11`. -/
def fermatEleven (k : Type u) [Field k] : MvPolynomial (Fin (3 + 1)) k :=
  MvPolynomial.X 0 ^ 11 + MvPolynomial.X 1 ^ 11 + MvPolynomial.X 2 ^ 11 +
    MvPolynomial.X 3 ^ 11

end AlgebraicGeometry.ProjectiveSpace.CompleteIntersection211

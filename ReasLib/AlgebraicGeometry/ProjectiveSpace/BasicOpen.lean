/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Coordinate
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.RingTheory.GradedAlgebra.HomogeneousLocalization.Algebra
public import Mathlib.RingTheory.Adjoin.Basic

/-!
# Section algebras on projective basic opens

The section algebra on a positive-degree homogeneous basic open is canonically the
degree-zero homogeneous localization. Fractions of degree-`d` monomials by the defining
form generate this algebra with at most `Nat.choose (n + d) n` generators.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace

variable {R : Type u} [CommRing R]

end AlgebraicGeometry.ProjectiveSpace

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.BaseChange
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.GradedPieces

/-!
# Base change for the graded pieces of projective space

Coefficient homomorphisms act semilinearly on integer homogeneous pieces.  On the dual pieces
appearing in top cohomology, base change is the semilinear extension of the monomial-coordinate
functional.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace

variable {R R' : Type u} [CommRing R] [CommRing R']

end AlgebraicGeometry.ProjectiveSpace

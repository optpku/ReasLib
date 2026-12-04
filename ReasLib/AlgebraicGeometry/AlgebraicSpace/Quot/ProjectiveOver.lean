/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ProjectiveSpace.MorphismProperties
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ProjectiveSpace.Twist
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.RationalHilbert
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints.Proper

/-!
# Projective-space imports for Quot

This module brings together projective space over an algebraic space, finite
presentation of morphisms, and the twisting sheaf `𝒪(1)`. It also re-exports
the imports for rational-polynomial Hilbert conditions and for relative
functors of points represented by proper morphisms.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Quot

end AlgebraicGeometry.AlgebraicSpace.Quot

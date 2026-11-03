/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.QuasiCoherent
public import ReasLib.CategoryTheory.ObjectProperty.Orthogonal.Retract
public import ReasLib.CategoryTheory.Pretriangulated.Admissible

/-!
# Admissibility of parasitic cohomology

The parasitic cohomology subcategory of `D_{LQCoh^{fbc}}(𝒪_X)` is left
admissible. Its left orthogonal is right admissible and maps equivalently
to the Verdier quotient `DerivedQCoh X`. Its essential image in
`D(X_fppf, 𝒪_X)` is stable under retracts.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace DerivedQCoh

namespace leftOrthogonalInclusion

end leftOrthogonalInclusion

end DerivedQCoh

end AlgebraicGeometry.AlgebraicStack

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField

/-!
# The function field of an affine integral scheme

For a domain `A`, the function field of `Spec A` carries its canonical
`A`-algebra structure. The `IsFractionRing` instance identifies this field
as the localization of `A` at its nonzero elements.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

variable {A : Type u} [CommRing A] [IsDomain A]

/-- A domain acts canonically on the function field of its affine spectrum. -/
noncomputable instance algebraFunctionField :
    Algebra A (Spec (CommRingCat.of A)).functionField :=
  instAlgebraCarrierFunctionFieldSpec (CommRingCat.of A)

/-- The function field of the affine spectrum of a domain is its canonical fraction ring. -/
instance isFractionRingFunctionField :
    IsFractionRing A (Spec (CommRingCat.of A)).functionField :=
  functionField_isFractionRing_of_affine (CommRingCat.of A)

end AlgebraicGeometry

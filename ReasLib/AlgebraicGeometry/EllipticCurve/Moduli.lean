/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import Mathlib.CategoryTheory.Category.Cat
public import ReasLib.AlgebraicGeometry.EllipticCurve.Family

/-!
# The category fibred in groupoids of elliptic curves

This file owns the category of geometric elliptic curves over schemes, the
forgetful functor to `Over (Spec ℤ)`, the resulting category fibred in
groupoids `M_{1,1}`, and classifying 1-morphisms of elliptic curves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.EllipticCurve

/-- The canonical final scheme `Spec ℤ` in universe `u`, identified with
`Spec (ULift ℤ)`. -/
abbrev Moduli.specInt : Scheme.{u} :=
  Spec (CommRingCat.of (ULift.{u} ℤ))

/-- `Moduli.specInt` is the spectrum of `ULift ℤ`. -/
theorem Moduli.specInt_eq :
    Moduli.specInt = Spec (CommRingCat.of (ULift.{u} ℤ)) := rfl

namespace Moduli

end Moduli

namespace Moduli

variable (U : Over specInt) (E : Over U.left) (zero : U.left ⟶ E.left)

end Moduli

end AlgebraicGeometry.EllipticCurve

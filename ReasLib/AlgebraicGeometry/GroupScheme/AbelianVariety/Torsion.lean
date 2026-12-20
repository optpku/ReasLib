/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.GroupScheme.MulBy
public import ReasLib.AlgebraicGeometry.GroupScheme.AbelianVariety.Dimension
public import ReasLib.AlgebraicGeometry.GroupScheme.AbelianVariety.Cube
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic
public import ReasLib.AlgebraicGeometry.GroupScheme.RationalPoints
public import ReasLib.AlgebraicGeometry.GroupScheme.Torsion
public import ReasLib.AlgebraicGeometry.GroupScheme.Torsion.Additive
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.PointsOver

/-!
# Torsion of abelian varieties

This module records finiteness, étaleness, and rational-point classification
results for torsion on abelian varieties.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped CategoryTheory.MonObj AbelianVariety

universe u

namespace AlgebraicGeometry.AbelianVariety

variable {k : Type u} [Field k] (A : SchemeOverField k) [GrpObj A] [AbelianVariety A]

/-- The field-specific consumer observes the canonical multiplication kernel carrier. -/
theorem torsionGroupScheme_carrier_is_canonical (n : ℕ) :
    (SchemeOverField.torsionGroupScheme A n).X =
      Scheme.GroupObject.multiplicationKernel A n :=
  SchemeOverField.torsionGroupScheme_X_eq_multiplicationKernel A n

end AlgebraicGeometry.AbelianVariety

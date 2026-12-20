/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.Product
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

/-!
# Cohomology of twists on a product of projective lines

This file records the closed-form cohomology dimensions of external tensor-product
twists on the product of two projective lines over a field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveLine.Product

/-- The closed-form cohomology dimension of a twist on the product of two projective lines. -/
def twistingSheafCohomologyFinrank (a b : ℤ) (i : ℕ) : ℕ :=
  match i with
  | 0 => (a + 1).toNat * (b + 1).toNat
  | 1 => (a + 1).toNat * (-b - 1).toNat + (-a - 1).toNat * (b + 1).toNat
  | 2 => (-a - 1).toNat * (-b - 1).toNat
  | _ => 0

end AlgebraicGeometry.ProjectiveLine.Product

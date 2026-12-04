/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle.Geometry
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DeRham.Wedge
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections

/-!
# De Rham operations for logarithmic normalization on punctured line bundles

This module re-exports the geometry of restricting forms to the punctured
line bundle and the restriction of scalars used to compare its de Rham terms
over the base. It also re-exports wedge multiplication on relative de Rham
complexes and the construction of pure tensor sections of module sheaves.
-/

@[expose] public section

open CategoryTheory ComplexShape Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle

variable {S X : Scheme.{u}} (f : X ⟶ S) (ℒ : X.Modules)

end AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle

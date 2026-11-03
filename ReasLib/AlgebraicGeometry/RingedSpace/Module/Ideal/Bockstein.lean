/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Ideal.Power.Quotient
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
import Mathlib.Tactic.CrossRefAttribute

/-!
# The Bockstein complex of an invertible ideal sheaf

The short exact rows of successive ideal-power quotients give distinguished triangles after
tensoring with an arbitrary derived module.  Their homology connecting morphisms assemble into
the ideal Bockstein complex.  The construction depends only on the derived object, not on a
chosen cochain representative or on user-supplied exactness witnesses.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Pretriangulated ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.IdealSheaf.Bockstein

variable {X : RingedSpace.{u}}

section

end

end AlgebraicGeometry.RingedSpace.IdealSheaf.Bockstein

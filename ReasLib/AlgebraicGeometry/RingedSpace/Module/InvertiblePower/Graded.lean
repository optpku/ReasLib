/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Algebra
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower.Comparison

/-!
# The graded algebra of integral powers of an invertible module

The integral tensor powers of an invertible module sheaf carry canonical unit and multiplication
maps.  Evaluating those maps on local sections gives a coherent `ℤ`-graded algebra sheaf.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.InvertiblePower

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.InvertiblePower

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TrivSqZeroExt
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition

/-!
# Square-zero extensions of ringed-space module sheaves

The structure sheaf of a ringed space together with a module sheaf gives the
canonical square-zero extension used for first-order thickenings.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

namespace SquareZeroSheaf

end SquareZeroSheaf

end AlgebraicGeometry.RingedSpace

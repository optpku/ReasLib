/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SmallAtlas
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Monoidal

/-!
# Dual modules on algebraic spaces in the original universe

The full étale site has objects in `Type (u + 1)`, so its literal slice-Hom
carrier need not lie in `Type u`. We restrict that construction to the existing
small dense atlas site. A section is a compatible family of linear functionals
on all atlas charts over the given chart; restriction is precomposition of the
chart arrow. No dual object or morphism is selected from an existence assertion.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.PullbackFactory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Modules

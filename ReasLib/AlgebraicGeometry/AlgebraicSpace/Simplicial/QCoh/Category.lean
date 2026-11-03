/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.RingedSite

/-!
# Quasi-coherent modules on the spaces-étale total site

A quasi-coherent module on `U_spaces,étale` is a module sheaf on
`etaleTotalRingedSite U` that is quasi-coherent in the sense of
`SheafOfModules.IsQuasicoherent`. The category of such sheaves is the
corresponding full subcategory `QCoh`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}} (U : SimplicialObject (AlgebraicSpace S))

namespace QCoh

end QCoh

variable {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Simplicial

end

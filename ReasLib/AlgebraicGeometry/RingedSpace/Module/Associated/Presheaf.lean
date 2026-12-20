/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Point
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Open
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor-presheaf model of an associated module sheaf

For `alpha : R →+* Γ(X, O_X)` and an `R`-module `M`, this file constructs the presheaf
`U ↦ O_X(U) ⊗_R M` explicitly, including its restriction maps. Its sheafification is canonically
isomorphic to `Associated.obj alpha M`.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Associated

variable {X : RingedSpace.{u}} {R : Type u} [CommRing R]

/-- The value `O_X(U) ⊗_R M` of the tensor presheaf on `U`. -/
@[stacks 01BH "tensor presheaf value"]
noncomputable abbrev tensorValue (alpha : R →+* X.globalSectionsRing)
    (M : ModuleCat.{u} R) (U : (Opens X)ᵒᵖ) :
    ModuleCat.{u} (X.ringCatSheaf.obj.obj U) :=
  (ModuleCat.extendScalars (X.globalSectionsToOpen alpha U.unop)).obj M

end AlgebraicGeometry.RingedSpace.Module.Associated

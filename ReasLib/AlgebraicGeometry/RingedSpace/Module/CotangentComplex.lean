/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition

/-!
# Cotangent complexes of morphisms of ringed spaces

This module specializes the sheaf-level cotangent complex to the canonical
inverse-image structure-sheaf morphism of a morphism of ringed spaces.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

open RingedSpace.Hom

variable {X S : RingedSpace.{u}}

/-- The notation `L[f]` for the cotangent complex of a morphism of ringed spaces. -/
scoped[AlgebraicGeometry] notation:max "L[" f "]" =>
  RingedSpace.cotangentComplex f

end AlgebraicGeometry.RingedSpace

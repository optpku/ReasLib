/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.LocallyQuasicoherent
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module

/-!
# Locally quasi-coherent modules on a category fibred in groupoids

An étale `𝒪_X`-module is locally quasi-coherent when its restriction to the small étale
site of the scheme underlying every object of `X` is quasi-coherent. The full subcategory
of such modules is `LQCoh 𝒪_X`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
  CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
  CategoryTheory.ObjectProperty Opposite
open AlgebraicGeometry
open SheafOfModules.RingedSite (ringedSiteModuleCategory)
open scoped SheafOfModules.RingedSite

noncomputable section

universe u v w

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

namespace LQCoh

end LQCoh

end AlgebraicGeometry.GroupoidsOver

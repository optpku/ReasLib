/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Pullback.FinitePresentation
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.InternalHom.Adjunction

/-! # Étale inverse image and internal Hom -/

@[expose] public section

open CategoryTheory CategoryTheory.Functor.LaxMonoidal CategoryTheory.MonoidalCategory
open FiberedCategoryOver.Groupoids SheafOfModules.RingedSite
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

end AlgebraicGeometry.GroupoidsOver

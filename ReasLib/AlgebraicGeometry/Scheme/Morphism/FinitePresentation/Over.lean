/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Operations

/-!
# Schemes of finite presentation over a base

This leaf owns the full subcategory of the slice `Over T` consisting of
finite-presentation morphisms to `T`. It uses the generic
`MorphismProperty.overObj` construction, and packages its stability under
base change as a functor between those slice subcategories.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

/-- The object property on `Over T` induced by finite-presentation scheme morphisms. -/
abbrev finitePresentationOverProperty (T : Scheme.{u}) : ObjectProperty (Over T) :=
  MorphismProperty.overObj @Scheme.Hom.FinitePresentation

/-- The full subcategory of schemes of finite presentation over a base scheme `T`. -/
abbrev FinitePresentationOver (T : Scheme.{u}) : Type (u + 1) :=
  (finitePresentationOverProperty T).FullSubcategory

namespace FinitePresentationOver

/-- The inclusion of schemes of finite presentation over `T` into all schemes over `T`. -/
abbrev inclusion (T : Scheme.{u}) : FinitePresentationOver T ⥤ Over T :=
  (finitePresentationOverProperty T).ι

end FinitePresentationOver

end AlgebraicGeometry

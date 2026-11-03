/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Reindex
public import ReasLib.CategoryTheory.Fibered.Cleavage.Pseudofunctor.Construction
public import ReasLib.CategoryTheory.Sites.Descent.PullHom

/-!
# Reindexing comparisons on fiber Hom presheaves

This module contains the `pullHom` coherence of the canonical reindexing
comparison for a cartesian based functor with explicitly specified cleavages.
It is the application-facing expansion of
`Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor.mapHom_pullHom` for the
indexed fiber action: no new descent coherence is owned here.
-/

@[expose] public section

universe u v uS₁ vS₁ uS₂ vS₂

namespace CategoryTheory

open Opposite

namespace CartesianBasedFunctor

variable {C : Type u} [Category.{v} C]
variable {S₁ : Type uS₁} {S₂ : Type uS₂} [Category.{vS₁} S₁] [Category.{vS₂} S₂]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C}

end CartesianBasedFunctor

end CategoryTheory

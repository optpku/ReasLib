/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Biproduct
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import ReasLib.CategoryTheory.Filtration.Strict.Abelian.Comparison
public import ReasLib.CategoryTheory.Filtration.Strict.Abelian.Stage
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullbacks of Filtered Objects

The pullback of `f : B ⟶ A` and `g : C ⟶ A` is modeled as the filtered kernel of
`biprod.desc f (-g)`.  This reuses the canonical filtered biproduct and induced kernel
filtration, and supplies the standard Mathlib `HasPullback` interface to downstream files.
-/

@[expose] public section

open CategoryTheory Limits

universe v u

noncomputable section

namespace CategoryTheory.FilteredObject.Hom

open FilteredObject

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A B D : FilteredObject C}

/-- The difference morphism `(f, -g) : B ⊞ D ⟶ A` whose kernel models the pullback. -/
private abbrev pullbackDifference (f : B ⟶ A) (g : D ⟶ A) : (B ⊞ D) ⟶ A :=
  biprod.desc f (-g)

/-- The canonical filtered pullback model as the filtered kernel of `(f, -g)`. -/
private abbrev pullbackModel (f : B ⟶ A) (g : D ⟶ A) : FilteredObject C :=
  kernel (pullbackDifference f g)

/-- The first projection from the filtered-kernel pullback model. -/
private abbrev pullbackModelFst (f : B ⟶ A) (g : D ⟶ A) : pullbackModel f g ⟶ B :=
  kernelι (pullbackDifference f g) ≫ biprod.fst

/-- The second projection from the filtered-kernel pullback model. -/
private abbrev pullbackModelSnd (f : B ⟶ A) (g : D ⟶ A) : pullbackModel f g ⟶ D :=
  kernelι (pullbackDifference f g) ≫ biprod.snd

end CategoryTheory.FilteredObject.Hom

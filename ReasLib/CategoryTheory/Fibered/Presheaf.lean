/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.OppositeLocallyDiscrete
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Choice.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Coherence
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Bicategory
import Mathlib.Tactic.CrossRefAttribute

/-!
# Presheaves on fibers of a fibered category

`restrict` restricts a presheaf on the total category to a fiber.
`restrictMap` gives the corresponding restriction of natural transformations.
-/

@[expose] public section

open CategoryTheory Opposite Functor.Fiber

noncomputable section

universe u v w vS a b

namespace CategoryTheory.FiberedCategoryOver.Presheaf

variable {C : Type u} [Category.{v} C]
variable (X : FiberedCategoryOver.{u, v, w, vS} C)
variable (A : Type a) [Category.{b} A]

/-- Restriction of a presheaf on the total category to the fiber over `U`. -/
@[stacks 08PE "presheaf restriction to a fiber"]
abbrev restrict (F : X.totalᵒᵖ ⥤ A) (U : C) : (X.p.Fiber U)ᵒᵖ ⥤ A :=
  (fiberInclusion (p := X.p) (S := U)).op ⋙ F

/-- Restriction sends a coefficient natural transformation to its fiberwise component. -/
@[stacks 08PE "presheaf restriction of coefficient morphisms"]
abbrev restrictMap {F G : X.totalᵒᵖ ⥤ A} (τ : F ⟶ G) (U : C) :
    restrict X A F U ⟶ restrict X A G U :=
  Functor.whiskerLeft
    ((fiberInclusion (p := X.p) (S := U)).op) τ

end CategoryTheory.FiberedCategoryOver.Presheaf

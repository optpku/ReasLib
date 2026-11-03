/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Sites.Point.Presheaf
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Grothendieck
public import ReasLib.CategoryTheory.Sites.CategoryCohomology.Bar.DeltaFunctor
public import ReasLib.CategoryTheory.Sites.CategoryCohomology.Derived
public import ReasLib.CategoryTheory.Sites.Chaotic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Computing category cohomology

The composable-arrow bar complex computes the right-derived limit of an additive presheaf.  On
the chaotic topology this identifies the entire functor `Sheaf.functorH` with bar cohomology,
functorially in the coefficient sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w

namespace CategoryTheory.CategoryCohomology

variable {C : Type u} [Category.{v} C]
variable [UnivLE.{max u v, w}]

section DerivedComparison

variable [HasLimitsOfShape Cᵒᵖ AddCommGrpCat.{w}]
variable [HasInjectiveResolutions (Cᵒᵖ ⥤ AddCommGrpCat.{w})]

end DerivedComparison

namespace Chaotic

section Point

variable [LocallySmall.{w} C]

end Point

section SheafCohomology

variable [HasSheafify (⊥ : GrothendieckTopology C) AddCommGrpCat.{w}]
variable [HasExt (Sheaf (⊥ : GrothendieckTopology C) AddCommGrpCat.{w})]

variable [LocallySmall.{w} C]

end SheafCohomology

end Chaotic

end CategoryTheory.CategoryCohomology

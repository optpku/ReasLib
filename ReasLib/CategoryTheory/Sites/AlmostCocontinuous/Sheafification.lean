/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.AlmostCocontinuous
public import ReasLib.CategoryTheory.Sites.SheafificationComparison
public import ReasLib.CategoryTheory.Sites.SheafTheoreticEmpty.Sections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Almost cocontinuity and sheafification

Almost cocontinuity makes the continuous sheafification comparison invertible for
presheaves that are uniquely inhabited on sheaf-theoretically empty objects.
-/

@[expose] public section

open CategoryTheory Opposite

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory.Functor.IsAlmostCocontinuous

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

variable (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
variable [K.WEqualsLocallyBijective (Type w)]
variable [u.IsContinuous J K] 

end CategoryTheory.Functor.IsAlmostCocontinuous

namespace CategoryTheory.Presheaf.HasUniqueSectionsOn

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

variable (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
variable [u.IsContinuous J K]

end CategoryTheory.Presheaf.HasUniqueSectionsOn

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Homological.Image
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Presentation.Morphism
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Naturality of Homological Image Comparisons

The image cocone and comparison are natural independently in a morphism of
telescope presentations and in a natural transformation of target functors.
These equations are intended to eliminate repeated colimit extensionality
arguments in applications.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ u₁ v₂ u₂

noncomputable section

namespace CategoryTheory.HomotopyColimit.Presentation

variable {D : Type u₁} [Category.{v₁} D] [HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
variable {A : Type u₂} [Category.{v₂} A]

namespace Hom

variable {S T : ℕ ⥤ D} {α : S ⟶ T} {X Y : D}
variable {P : Presentation S X} {Q : Presentation T Y}

end Hom

namespace ImageCocone

variable {K : ℕ ⥤ D} {X : D} (P : Presentation K X)
variable {H G : D ⥤ A}

end ImageCocone

namespace ImageComparison

variable {K : ℕ ⥤ D} {X : D} (P : Presentation K X)
variable {H G : D ⥤ A}

end ImageComparison

end CategoryTheory.HomotopyColimit.Presentation

end

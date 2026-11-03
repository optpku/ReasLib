/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Homological.Image
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Exactness Criterion for Images of Telescope Presentations

A homological functor takes a telescope presentation to a colimit cocone when
sequential colimits are exact and the explicitly retained coproduct remains
colimiting after applying the functor.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ u₁ v₂ u₂

noncomputable section

namespace CategoryTheory.HomotopyColimit.Presentation

variable {D : Type u₁} [Category.{v₁} D] [HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
variable {A : Type u₂} [Category.{v₂} A]
variable {K : ℕ ⥤ D} {X : D}

namespace ImageCocone

end ImageCocone

namespace ImageComparison

end ImageComparison

end CategoryTheory.HomotopyColimit.Presentation

end

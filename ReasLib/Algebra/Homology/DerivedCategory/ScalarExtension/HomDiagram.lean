/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Tactic.CrossRefAttribute

/-!
# Concrete filtered Hom diagrams

This leaf owns the data layer for a filtered Hom computation.  A caller gives
the actual stage functor, target type, and stage-to-target maps; the generic
filtered-colimit consequences remain in `DerivedCategory.FilteredColimit`.
No ring, tensor, or derived-category choice is hidden here, so the same owner
can be instantiated by module, sheaf, or triangulated Hom systems.

@stack 0DHX
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.DerivedCategory.FilteredColimit

variable {I : Type v} [Category.{w} I]

/-- A category-colimit certificate is independent of any derived or ring model. -/
@[stacks 0DHX "category-colimit certificate for a stage diagram"]
structure CategoryColimit (C : I ⥤ Cat.{u}) where
  /-- The category-valued cocone. -/
  cocone : Cocone C
  /-- The universal property of the cocone. -/
  isColimit : IsColimit cocone

namespace CategoryColimit

/-- The canonical certificate when the category-valued colimit is available. -/
@[stacks 0DHX "canonical category-colimit certificate"]
noncomputable def ofHasColimit (C : I ⥤ Cat.{u}) [HasColimit C] : CategoryColimit C :=
  { cocone := colimit.cocone C
    isColimit := colimit.isColimit C }

end CategoryColimit

/-- `0DHX`: explicit stage maps into a target for a filtered Hom diagram. -/
@[stacks 0DHX "concrete filtered Hom diagram data"]
structure HomDiagram (F : I ⥤ Type u) (T : Type u) where
  /-- The map from each stage into the target. -/
  ι : ∀ i, F.obj i → T
  /-- Compatibility of the stage maps with every transition morphism. -/
  natural : ∀ ⦃i j⦄ (f : i ⟶ j) (x : F.obj i),
    ι j (F.map f x) = ι i x

namespace HomDiagram

variable {F : I ⥤ Type u} {T : Type u} (D : HomDiagram F T)

section

variable [IsFilteredOrEmpty I]

end

end HomDiagram

end CategoryTheory.DerivedCategory.FilteredColimit

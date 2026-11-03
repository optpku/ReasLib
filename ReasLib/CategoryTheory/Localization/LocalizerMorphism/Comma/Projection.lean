/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Comma.Computation

/-!
# Projection comparisons for localizer-morphism comma functors

The induced localization-comma functors commute with their source/target projections by
canonical natural isomorphisms whose components are identities.  Whiskering these comparisons
gives the diagram isomorphisms needed by pointwise Kan-extension and derived-functor arguments,
without transporting diagrams through an equality of functors.
-/

@[expose] public section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.LocalizerMorphism

variable {C₁ : Type u₁} {C₂ : Type u₂} {D : Type u₃}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} D]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}

namespace costructuredArrow

namespace compProjIso

end compProjIso

namespace diagramIso

end diagramIso

namespace diagramIsoOfIso

end diagramIsoOfIso

end costructuredArrow

namespace structuredArrow

namespace compProjIso

end compProjIso

namespace diagramIso

end diagramIso

namespace diagramIsoOfIso

end diagramIsoOfIso

end structuredArrow

end CategoryTheory.LocalizerMorphism

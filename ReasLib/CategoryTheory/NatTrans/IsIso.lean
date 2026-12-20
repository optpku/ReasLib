/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Isomorphism Loci of Natural Transformations

The isomorphism locus of a natural transformation is invariant along a source morphism whenever
both functors send that morphism to an isomorphism. This form is useful for localization arguments:
the source morphism itself need not be an isomorphism.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.NatTrans

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
variable {F G : C ⥤ D} (α : F ⟶ G)

/-- The objects at which a natural transformation is an isomorphism. -/
@[stacks 0BZ3 "isomorphism locus of a natural transformation"]
abbrev isomorphismLocus : ObjectProperty C :=
  fun X ↦ IsIso (α.app X)

end CategoryTheory.NatTrans

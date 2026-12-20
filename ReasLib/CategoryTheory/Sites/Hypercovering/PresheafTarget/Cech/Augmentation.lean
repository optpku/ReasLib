/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Cech.Refinement
import Mathlib.Tactic.CrossRefAttribute

/-!
# Augmented Cech complexes of presheaf-target hypercoverings

This leaf relates the augmentation of a presheaf-target hypercovering to degree-zero Cech
cohomology. The complex and cohomology objects themselves remain owned by
`HypercoveringOf.Cech`.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory.HypercoveringOf.Cech

open Limits Opposite

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable [HasWeakSheafify J AddCommGrpCat.{max w v}]
variable {G : Cᵒᵖ ⥤ Type (max w v)}

/-- Sections of a type-valued presheaf with coefficients in an abelian sheaf, represented by
morphisms from its free abelian sheafification. -/
abbrev targetSections (G : Cᵒᵖ ⥤ Type (max w v))
    (I : Sheaf J AddCommGrpCat.{max w v}) : AddCommGrpCat.{max u v w} :=
  (sectionsFunctor I).obj (op G)

end CategoryTheory.HypercoveringOf.Cech

/- The `sorryAx` contribution to `zeroFork` is confined to the proposition-valued commutativity
field supplied by `augmentationMap_condition`; its vertex and leg are explicit. -/

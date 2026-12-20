/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Sites.Cech.Cofinal.FixedTarget
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite fixed-target cofinal Cech systems

This leaf is the universe-polymorphic, fixed-target form of Lemma 21.16.1.  Finiteness is a
property of each selected cover; no finite-product instance is required for unrelated slices.
As in `CofinalSystem`, cofinality tests covering families with index types in `Type w`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe i vi z w v u

namespace CategoryTheory.Sheaf.Cech.FixedTarget

variable {C : Type u} [Category.{v} C]

/-- A fixed-target cofinal Cech system whose selected covers have finite index. -/
@[stacks 0739 "finite fixed-target cofinal Cech system"]
structure FiniteCoverings
    (J : GrothendieckTopology C) (B : Set C)
    (Cov : ∀ U : C, Set (Cover.{w} U)) : Prop
    extends CofinalSystem J B Cov where
  /-- Every selected cover has finite index. -/
  finite : ∀ ⦃U : C⦄ {cover : Cover.{w} U}, cover ∈ Cov U →
    Finite cover.toFormalCoproduct.I

namespace FiniteCoverings.Compatibility

/-- Every original member of a selected finite cover lies in the controlled object family. -/
theorem members_mem
    {J : GrothendieckTopology C} {B : Set C}
    {Cov : ∀ U : C, Set (Cover.{w} U)}
    (hCov : FiniteCoverings J B Cov) {U : C} {cover : Cover.{w} U}
    (hcover : cover ∈ Cov U) (i : cover.toFormalCoproduct.I) :
    (cover.family i).left ∈ B := by
  exact CofinalSystem.members_mem hCov.toCofinalSystem hcover i

end FiniteCoverings.Compatibility

namespace FiniteCoverings

-- Preserve the existing facade name without declaring over the inherited `members_mem` field.
export Compatibility (members_mem)

end FiniteCoverings

section Cohomology

variable {J : GrothendieckTopology C}
variable {I : Type i} [Category.{vi} I] [IsFiltered I]
variable [HasSheafify J AddCommGrpCat.{max w v}]
variable [HasExt.{z} (Sheaf J AddCommGrpCat.{max w v})]

end Cohomology

end CategoryTheory.Sheaf.Cech.FixedTarget

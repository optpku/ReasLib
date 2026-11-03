/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.RingedSite.Module.UniverseComparison
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.GrothendieckLarge
public import stacks_project.Chap96.Lemma_96_12_3_Pullback
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfCocontinuous
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Algebra.Category.Ring.FilteredColimits

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.GroupoidsOver FiberedCategoryOver.Groupoids
noncomputable section
universe u

namespace CategoryTheory.SiteUniverse

/-- A value universe containing this site's objects admits type sheafification. -/
theorem types {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C) :
    HasSheafify J (Type (u + 1)) := by infer_instance

/-- The same universe admits additive-group sheafification. -/
theorem additiveGroups {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C) :
    HasSheafify J AddCommGrpCat.{u + 1} := by infer_instance

/-- The exact abelian sheafification is described by local bijections. -/
theorem localBijections {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C) :
    J.WEqualsLocallyBijective AddCommGrpCat.{u + 1} := by infer_instance

/-- The genuine full comma limit fits in the specified value universe. -/
theorem rightKan {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) (P : Cᵒᵖ ⥤ Type (u + 1)) : F.op.HasPointwiseRightKanExtension P := by
  intro V
  -- Local instance justification (defeq pin): the full structured-arrow index has objects in u+1.
  letI : HasLimitsOfShape (StructuredArrow V F.op) (Type (u + 1)) := by infer_instance
  infer_instance

end CategoryTheory.SiteUniverse

namespace AlgebraicGeometry.GroupoidsOver
variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver

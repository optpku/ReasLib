/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import ReasLib.CategoryTheory.Sites.Cech.Basic
public import ReasLib.CategoryTheory.Sites.Cech.Comparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Acyclic Čech intersections

This leaf owns the source-facing acyclic-intersection criterion for a Čech-to-site comparison.
The intersection predicate is independent of a chosen spectral-sequence implementation and is
therefore the reusable API seen by downstream developments.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {U : C} {ι : Type w} [HasFiniteProducts (Over U)]
variable [HasSheafify J AddCommGrpCat.{v}]
variable [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]

/-- A covering family has acyclic Čech intersections for `F` when all positive-degree site
cohomology objects vanish on every iterated intersection of its formal Čech coproduct. -/
@[stacks 03F7 "acyclic intersections for a Cech covering"]
def HasAcyclicCechIntersections
    (family : ι → Over U) (F : Sheaf J AddCommGrpCat.{v}) : Prop :=
  ∀ (q : ℕ+) (n : ℕ)
    (i : cechCoverIntersectionIndex (FormalCoproduct.mk ι family) n),
      IsZero (F.H' q.1 (cechCoverIntersectionObject
        (FormalCoproduct.mk ι family) n i))

variable [HasProducts AddCommGrpCat.{v}]
variable [HasWeakSheafify J AddCommGrpCat.{v}]
variable
  [Functor.HasRightDerivedFunctor
    ((siteAbelianSectionsFunctor J U).mapHomotopyCategoryPlus ⋙
      DerivedCategory.Plus.Qh)
    (HomotopyCategory.Plus.quasiIso (Sheaf J AddCommGrpCat.{v}))]

end CategoryTheory

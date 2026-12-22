/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cohomology.Objectwise
public import Mathlib.Algebra.Category.Grp.Ulift
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.Map
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct.Covering
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Category
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Cech.Refinement
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Cech.DerivedComparison

/-!
# Derived comparison for fixed-target hypercoverings

This leaf places the nonnegative Cech complex of a fixed-target hypercovering in the
bounded-below derived category and compares it with derived cohomology over the
universe-raised representable presheaf of the target.  Taking homology is exposed as a
separate degreewise API.
-/

@[expose] public section

noncomputable section

universe d w v u

namespace CategoryTheory.Hypercovering.Cech

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [Limits.HasPullbacks C]
variable [HasSheafify J AddCommGrpCat.{max w v}]
variable [HasDerivedCategory.{d} (Sheaf J AddCommGrpCat.{max w v})]
variable [HasDerivedCategory.{d} AddCommGrpCat.{max u v w}]
variable {X : C}
variable
  [(Sheaf.CohomologyOverPresheaf.homFunctor J
      (uliftYoneda.{w}.obj X)).toBoundedBelowDerived.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso
      (Sheaf J AddCommGrpCat.{max w v}))]

/-- Derived cohomology over the universe-raised representable presheaf of `X`, functorially
in the coefficient sheaf. -/
@[stacks 01GY "derived comparison target"]
abbrev derivedTarget :
    Sheaf J AddCommGrpCat.{max w v} ⥤
      DerivedCategory.Plus AddCommGrpCat.{max u v w} :=
  HypercoveringOf.Cech.derivedTarget (J := J) (G := uliftYoneda.{w}.obj X)

namespace DerivedComparison

end DerivedComparison

end CategoryTheory.Hypercovering.Cech

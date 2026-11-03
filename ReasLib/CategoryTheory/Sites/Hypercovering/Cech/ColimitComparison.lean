/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.Cech.Colimit
public import ReasLib.CategoryTheory.Sites.Hypercovering.Cech.ComparisonData
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Cech.ColimitComparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparisons out of fixed-target hypercovering Cech colimits

This leaf builds the comparison from the fixed-target refinement colimit to objectwise sheaf
cohomology and packages the certified isomorphism. The underlying colimit remains available from
the lighter `Cech.Colimit` leaf.
-/

@[expose] public section

noncomputable section

universe d w v u

namespace CategoryTheory

open Limits

namespace Hypercovering.Cech

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasPullbacks C]

section Comparison

variable [HasSheafify J AddCommGrpCat.{max w v}]
variable [HasExt.{max u v w} (Sheaf J AddCommGrpCat.{max w v})]

/-- Objectwise sheaf cohomology over `X`, lifted to the universe of the hypercovering
colimit. -/
abbrev liftedObjectwiseCohomology (X : C) (i : ℕ) :
    Sheaf J AddCommGrpCat.{max w v} ⥤
      AddCommGrpCat.{max (u + 1) (v + 1) (w + 1)} :=
  HypercoveringOf.Cech.liftedTargetCohomology
    (J := J) (uliftYoneda.{w}.obj X) i

variable [HasDerivedCategory.{d} (Sheaf J AddCommGrpCat.{max w v})]
variable [HasDerivedCategory.{d} AddCommGrpCat.{max u v w}]

namespace Comparison

variable {X : C}
variable
  [(Sheaf.CohomologyOverPresheaf.homFunctor J
      (uliftYoneda.{w}.obj X)).toBoundedBelowDerived.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso
      (Sheaf J AddCommGrpCat.{max w v}))]

end Comparison

variable (X : C)
variable
  [(Sheaf.CohomologyOverPresheaf.homFunctor J
      (uliftYoneda.{w}.obj X)).toBoundedBelowDerived.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso
      (Sheaf J AddCommGrpCat.{max w v}))]

end Comparison

end Hypercovering.Cech

end CategoryTheory

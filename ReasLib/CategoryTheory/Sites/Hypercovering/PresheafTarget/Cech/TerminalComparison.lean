/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Cech.ColimitComparison
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Cech.Representatives
import Mathlib.Tactic.CrossRefAttribute

/-!
# Site cohomology from terminal-target hypercovering Cech colimits

This leaf specializes the presheaf-target colimit and comparison APIs to the terminal presheaf.
It exposes the certified comparison with site cohomology and the corresponding representative
and common-refinement criteria without enlarging the imports of the generic representative API.
-/

@[expose] public section

noncomputable section

universe d w v u

namespace CategoryTheory.HypercoveringOf.Cech.Terminal

open Limits

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

section Cohomology

variable [HasWeakSheafify J AddCommGrpCat.{max w v}]

end Cohomology

section Comparison

variable [HasSheafify J AddCommGrpCat.{max w v}]
variable [HasExt.{max u v w} (Sheaf J AddCommGrpCat.{max w v})]
variable [HasDerivedCategory.{d} (Sheaf J AddCommGrpCat.{max w v})]
variable [HasDerivedCategory.{d} AddCommGrpCat.{max u v w}]
variable
  [(Sheaf.CohomologyOverPresheaf.homFunctor J
      (Presheaf.terminal C)).toBoundedBelowDerived.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso
      (Sheaf J AddCommGrpCat.{max w v}))]

/-- The standard `Ext` model for site cohomology as a functor of the coefficient sheaf. -/
abbrev siteCohomologyFunctor (i : ℕ) :
    Sheaf J AddCommGrpCat.{max w v} ⥤ AddCommGrpCat.{max u v w} :=
  Abelian.extFunctorObj
    (J.freeAbelianSheaf (Presheaf.terminal C) : Sheaf J AddCommGrpCat.{max w v}) i

/-- The standard `Ext` model for site cohomology with a fixed coefficient sheaf. -/
abbrev siteCohomology (I : Sheaf J AddCommGrpCat.{max w v}) (i : ℕ) :
    AddCommGrpCat.{max u v w} :=
  (siteCohomologyFunctor i).obj I

/-- The standard site-cohomology functor raised to the universe of the hypercovering colimit. -/
abbrev liftedSiteCohomologyFunctor (i : ℕ) :
    Sheaf J AddCommGrpCat.{max w v} ⥤
      AddCommGrpCat.{max (u + 1) (v + 1) (w + 1)} :=
  liftedTargetCohomology (J := J) (Presheaf.terminal C) i

/-- The standard site-cohomology group raised to the universe of the hypercovering colimit. -/
abbrev liftedSiteCohomology
    (I : Sheaf J AddCommGrpCat.{max w v}) (i : ℕ) :
    AddCommGrpCat.{max (u + 1) (v + 1) (w + 1)} :=
  (liftedSiteCohomologyFunctor i).obj I

namespace Comparison

end Comparison

end Comparison

end CategoryTheory.HypercoveringOf.Cech.Terminal

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Sites.Cohomology.Presheaf.Derived
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Cech.Refinement

/-!
# Derived comparison for presheaf-target hypercoverings

This leaf places the product-sections Cech complex and derived cohomology over the target
presheaf in the same bounded-below derived category.  The primary comparison is consequently a
single natural transformation of `D⁺`-valued coefficient functors; degreewise comparisons are
obtained by applying the homology functor.
-/

@[expose] public section

noncomputable section

universe d w v u

namespace CategoryTheory.HypercoveringOf.Cech

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable [HasSheafify J AddCommGrpCat.{max w v}]
variable [HasDerivedCategory.{d} (Sheaf J AddCommGrpCat.{max w v})]
variable [HasDerivedCategory.{d} AddCommGrpCat.{max u v w}]
variable {G : Cᵒᵖ ⥤ Type (max w v)}
variable
  [(Sheaf.CohomologyOverPresheaf.homFunctor J G).toBoundedBelowDerived.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso (Sheaf J AddCommGrpCat.{max w v}))]

/-- Derived cohomology over `G`, restricted to coefficient sheaves placed in degree zero. -/
@[stacks 09VX "derived presheaf-cohomology target"]
abbrev derivedTarget :
    Sheaf J AddCommGrpCat.{max w v} ⥤
      DerivedCategory.Plus AddCommGrpCat.{max u v w} :=
  Sheaf.CohomologyOverPresheaf.coefficientFunctor J G

namespace DerivedComparison

end DerivedComparison

end CategoryTheory.HypercoveringOf.Cech

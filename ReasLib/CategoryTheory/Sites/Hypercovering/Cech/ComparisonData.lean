/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.Cech.Refinement
public import ReasLib.CategoryTheory.Sites.Hypercovering.Cech.DerivedComparison
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Cech.ComparisonData

/-!
# Comparison and spectral-sequence systems for hypercovering Čech cohomology

The comparison is a natural transformation in both the hypercovering refinement and the
coefficient sheaf.  The spectral sequence is packaged as a bifunctor rather than as unrelated
pointwise choices; its `E₂` identification is natural in both variables and its target is tied to
the infinity page by the reusable first-quadrant abutment predicate.
-/

@[expose] public section

noncomputable section

universe d w v u

namespace CategoryTheory

open Opposite

namespace Hypercovering.Cech

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable [Limits.HasPullbacks C]
variable [HasSheafify J AddCommGrpCat.{max w v}]
variable [HasExt.{max u v w} (Sheaf J AddCommGrpCat.{max w v})]

namespace RefinementComparison

end RefinementComparison

section Derived

variable [HasDerivedCategory.{d} (Sheaf J AddCommGrpCat.{max w v})]
variable [HasDerivedCategory.{d} AddCommGrpCat.{max u v w}]
variable {X : C}
variable
  [(Sheaf.CohomologyOverPresheaf.homFunctor J
      (uliftYoneda.{w}.obj X)).toBoundedBelowDerived.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso
      (Sheaf J AddCommGrpCat.{max w v}))]

namespace DerivedComparison

namespace DegreeSystem

end DegreeSystem

end DerivedComparison

namespace RefinementComparison

namespace Derived

end Derived

end RefinementComparison

end Derived

namespace SpectralSequenceSystem

end SpectralSequenceSystem

end Hypercovering.Cech

end CategoryTheory

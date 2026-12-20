/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Abutment
public import ReasLib.CategoryTheory.Sites.Cohomology.Terminal
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Cech.DerivedComparison
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Cech.Refinement
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison systems for presheaf-target hypercoverings

The Cech-to-Ext comparison is a natural transformation in the coefficient sheaf.  The associated
spectral sequences form a bifunctor, contravariant in the hypercovering and covariant in the
coefficient sheaf; their second pages use the topology-independent additive-presheaf Cech owner.
-/

@[expose] public section

noncomputable section

universe d w v u

namespace CategoryTheory.HypercoveringOf.Cech

open Opposite

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable [HasSheafify J AddCommGrpCat.{max w v}]
variable [HasExt.{max u v w} (Sheaf J AddCommGrpCat.{max w v})]
variable {G : Cᵒᵖ ⥤ Type (max w v)}

/-- Cohomology over the target presheaf as a functor of the coefficient sheaf. -/
abbrev degreeComparisonTarget (G : Cᵒᵖ ⥤ Type (max w v)) (i : ℕ) :
    Sheaf J AddCommGrpCat.{max w v} ⥤ AddCommGrpCat.{max u v w} :=
  Sheaf.cohomologyOverPresheafFunctor.{max u v w, w, v, u} J G i

section Derived

variable [HasDerivedCategory.{d} (Sheaf J AddCommGrpCat.{max w v})]
variable [HasDerivedCategory.{d} AddCommGrpCat.{max u v w}]
variable
  [(Sheaf.CohomologyOverPresheaf.homFunctor J
      G).toBoundedBelowDerived.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso
      (Sheaf J AddCommGrpCat.{max w v}))]

namespace DerivedComparison

namespace DegreeSystem

end DegreeSystem

end DerivedComparison

namespace RefinementComparison

end RefinementComparison

end Derived

namespace SpectralSequenceSystem

end SpectralSequenceSystem

end CategoryTheory.HypercoveringOf.Cech

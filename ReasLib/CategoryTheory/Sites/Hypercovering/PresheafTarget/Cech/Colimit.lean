/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Ulift
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Cech.Refinement
import Mathlib.Tactic.CrossRefAttribute

/-!
# Presheaf-target hypercovering Cech cohomology as a refinement colimit

The canonical colimit is formed once in the category of coefficient-valued functors. Evaluation
at a coefficient sheaf then recovers the corresponding fixed-coefficient colimit up to canonical
isomorphism. Comparison maps out of this colimit live in the separate `ColimitComparison` leaf.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory.HypercoveringOf.Cech

open Limits

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable {G : Cᵒᵖ ⥤ Type (max w v)}

/-- The universe lift used before taking a colimit over presheaf-target hypercoverings. -/
abbrev universeLift.{s} : AddCommGrpCat.{s} ⥤ AddCommGrpCat.{s + 1} :=
  AddCommGrpCat.uliftFunctor.{s + 1, s}

/-- Postcomposition with the universe lift for functors of the coefficient sheaf. -/
abbrev coefficientLift :
    (Sheaf J AddCommGrpCat.{max w v} ⥤ AddCommGrpCat.{max u v w}) ⥤
      (Sheaf J AddCommGrpCat.{max w v} ⥤
        AddCommGrpCat.{max (u + 1) (v + 1) (w + 1)}) :=
  (Functor.whiskeringRight
    (Sheaf J AddCommGrpCat.{max w v}) AddCommGrpCat.{max u v w}
    AddCommGrpCat.{max (u + 1) (v + 1) (w + 1)}).obj universeLift.{max u v w}

section Cohomology

variable [HasWeakSheafify J AddCommGrpCat.{max w v}]

namespace cohomologyFunctor

end cohomologyFunctor

namespace cohomologyFunctor.objIsoColimit

end cohomologyFunctor.objIsoColimit

end Cohomology

end CategoryTheory.HypercoveringOf.Cech

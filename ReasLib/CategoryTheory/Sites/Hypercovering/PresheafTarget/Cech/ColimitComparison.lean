/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Cech.Colimit
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Cech.ComparisonData
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparisons out of presheaf-target hypercovering Cech colimits

A refinement-natural family of stage comparisons is a cocone on the coefficient-valued Cech
diagram. This leaf descends that family to the canonical colimit without burdening users of the
underlying colimit construction with derived-comparison dependencies.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory.HypercoveringOf.Cech

open Limits

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

section Comparison

variable [HasSheafify J AddCommGrpCat.{max w v}]
variable [HasExt.{max u v w} (Sheaf J AddCommGrpCat.{max w v})]

/-- Cohomology over the target presheaf, lifted functorially in the coefficient sheaf. -/
abbrev liftedTargetCohomology (G : Cᵒᵖ ⥤ Type (max w v)) (i : ℕ) :
    Sheaf J AddCommGrpCat.{max w v} ⥤
      AddCommGrpCat.{max (u + 1) (v + 1) (w + 1)} :=
  degreeComparisonTarget (J := J) G i ⋙ AddCommGrpCat.uliftFunctor.{max (u + 1) (v + 1) (w + 1), max u v w}

end Comparison

end CategoryTheory.HypercoveringOf.Cech

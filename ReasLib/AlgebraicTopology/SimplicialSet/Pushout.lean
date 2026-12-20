/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import ReasLib.AlgebraicTopology.SimplicialSet.Objwise
public import ReasLib.AlgebraicTopology.SimplicialSet.Dimension
public import ReasLib.CategoryTheory.Limits.FunctorCategory.Pointwise.Pushout

/-!
# Pushouts of simplicial sets

This file records closure properties of simplicial-set pushouts that follow degreewise from
pushouts of types. The statements use the canonical pushout in the functor category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

noncomputable section

universe u

namespace SSet

namespace evaluation

/-- Evaluation of a simplicial-set pushout is canonically isomorphic to the corresponding
type-theoretic pushout. -/
@[stacks 016W "evaluation to the type-theoretic pushout"]
noncomputable def pushoutIso {U V W : SSet.{u}}
    (a : U ⟶ V) (b : U ⟶ W) (Δ : SimplexCategoryᵒᵖ) :
    (pushout a b).obj Δ ≅ Types.Pushout (a.app Δ) (b.app Δ) :=
  FunctorCategory.evaluation.pushoutIso a b Δ ≪≫
    IsColimit.coconePointUniqueUpToIso
      (pushout.isColimit (a.app Δ) (b.app Δ))
      (Types.Pushout.isColimitCocone (a.app Δ) (b.app Δ))

namespace pushoutIso

end pushoutIso

end evaluation

end SSet

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Coskeleton.Degreewise
public import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.KanExtension.FiniteInstances
import StacksCheckRecall

/-!
@stack 0183

# Lemma 14.19.2 compatibility facade

The finite truncated-simplex indexing and pointwise right-Kan-extension API is owned by
`ReasLib.AlgebraicTopology.SimplexCategory.Truncated.{Finite,KanExtension}`.
This module retains the historical Chapter 14 import path and source traceability.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
variable (m n : ℕ) (U : SimplicialObject.Truncated C m)

open SimplicialObject.Truncated.coskeleton

/- Lemma 14.19.2: the matching category and finite-limit pointwise right Kan extension are
owned by the neutral truncated-simplex support API. -/
#check SimplexCategory.Truncated.matchingIndex

#check degree.Index
#check degree.Index.map
#check degree.diagram

/- The canonical degreewise coskeleton formula is the objectwise right-Kan-extension limit
coordinate. -/
#check Functor.RightKanExtension.objIsoLimit

variable (f : degree.Index m ⦋n⦌)

/- The companion projection formula is the generic objectwise right-Kan-extension theorem. -/
#check Functor.RightKanExtension.objIsoLimit.hom_π

variable (Δ Δ' : SimplexCategory) (φ : Δ ⟶ Δ')

/- The objectwise right-Kan-extension owner expresses the simplicial structure map as the limit
comparison induced by precomposition with `φ.op`. -/

variable (g : degree.Index m Δ)

/- The canonical objectwise limit coordinate says that the coskeleton structure map sends each
projection to the projection indexed by the reindexed structured arrow. -/

end CategoryTheory

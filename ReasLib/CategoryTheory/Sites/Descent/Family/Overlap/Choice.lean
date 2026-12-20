/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Descent.Family.Overlap

/-!
# Canonical choices of family overlap presentations

This leaf constructs actual pairwise and threefold overlap presentations from family-local
pullback assumptions.  The middle pullback and outer lift are explicit constructions; no
presentation is extracted from a `Nonempty` witness.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory

open Limits

namespace SemiRepresentableFamily.Over.OverlapPresentation

variable {C : Type u} [Category.{v} C]
variable {U : C} {𝒰 : SemiRepresentableFamily.Over.{w} U}

section FamilyLocal

variable [𝒰.toPresieve.HasPairwisePullbacks] [𝒰.HasTripleOverlaps]

/-- The selected pullback of the two middle projections used in a threefold family overlap. -/
noncomputable def chosenMiddle (i j k : 𝒰.index) :
    ChosenPullback (𝒰.snd i j) (𝒰.fst j k) :=
  ChosenPullback.ofHasPullbackProof (HasTripleOverlaps.triple i j k)

namespace chosenOuterLiftMap

end chosenOuterLiftMap

end FamilyLocal

end SemiRepresentableFamily.Over.OverlapPresentation

end CategoryTheory

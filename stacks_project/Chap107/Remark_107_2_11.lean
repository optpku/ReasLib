/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Deformation.Presentation
import StacksCheckRecall

/-! # Versal cogroupoid presentations -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite IsLocalRing

open FiberedCategoryOver.Groupoids
open CompleteLocalAlgCat
open GroupoidInFunctors
open scoped Bicategory BasedFunctor

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.Predeformation

variable {S : Scheme.{u}} [IsLocallyNoetherian S] {X : GroupoidsOver S}

  {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ] 
  
  (openImmersion : Spec (CommRingCat.of Λ) ⟶ S)
  [IsOpenImmersion openImmersion]

/- Remark 107.2.11. A compatible versal cogroupoid presents the deformation category
and its completion, and its object algebra is a versal ring. -/

end AlgebraicGeometry.GroupoidsOver.Predeformation

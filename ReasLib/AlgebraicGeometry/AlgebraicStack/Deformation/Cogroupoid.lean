/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Deformation.Presentation

/-! # Compatible cogroupoid presentations of predeformation functors -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite

open FiberedCategoryOver.Groupoids
open CompleteLocalAlgCat
open GroupoidInFunctors
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.Predeformation

variable {S : Scheme.{u}} [IsLocallyNoetherian S] {X : GroupoidsOver S}

  {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ] 
  
  (openImmersion : Spec (CommRingCat.of Λ) ⟶ S)
  [IsOpenImmersion openImmersion]

end AlgebraicGeometry.GroupoidsOver.Predeformation

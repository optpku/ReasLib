/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Groupoid.CoyonedaPresentation
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Bundled
public import ReasLib.AlgebraicGeometry.AlgebraicStack.FieldValuedPoint.Fiber
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Deformation
public import ReasLib.AlgebraicGeometry.AlgebraicStack.VersalRing
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Pushout
public import ReasLib.AlgebraicGeometry.FormalDeformation.SmoothPowerSeries
public import ReasLib.AlgebraicGeometry.FormalDeformation.Groupoid.Presentation
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.Existence

/-! # Versal cogroupoid presentations at field-valued points -/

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

end AlgebraicGeometry.GroupoidsOver.Predeformation

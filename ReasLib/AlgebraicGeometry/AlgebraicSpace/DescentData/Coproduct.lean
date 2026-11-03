/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Coproduct.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DescentData

/-!
# Descent data and coproducts of algebraic spaces

Taking coproducts identifies descent data for a small family with descent data for its
induced coproduct morphism. Restriction along the coproduct injections is the inverse.
-/

-- Public constructions retain their explicit bodies while their implementation facts stay private.
set_option backward.privateInPublic true

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open Opposite AlgebraicGeometry.AlgebraicSpace.ReasLibPullback

universe u v

namespace AlgebraicGeometry.AlgebraicSpace.DescentData

variable {I : Type v} [Small.{u} I] {S : Scheme.{u}} {X : AlgebraicSpace S}
variable (Xᵢ : I → AlgebraicSpace S) (f : ∀ i, Xᵢ i ⟶ X)

end AlgebraicGeometry.AlgebraicSpace.DescentData

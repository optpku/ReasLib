/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Milnor

@[expose] public section

/-!
# Milnor Maps on Explicit Product Cones

This leaf formulates the Milnor difference map on a supplied product
`LimitCone`, rather than on the product selected by a `HasProduct` instance.
It is the neutral owner used by constructions that must retain their chosen
product and its projections as explicit data.
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.SequentialInverseSystem.Milnor.ProductCone

variable {C : Type u} [Category.{v} C]

/-- The `n`th projection of an explicitly supplied product cone. -/
def projection {K : SequentialInverseSystem C}
    (P : LimitCone (Discrete.functor K.family)) (n : ℕ) :
    P.cone.pt ⟶ K.obj (op n) :=
  P.cone.π.app ⟨n⟩

section

variable [Preadditive C]

/-- The Milnor difference endomorphism on an explicitly supplied product cone. -/
@[stacks 08TC]
def difference (K : SequentialInverseSystem C)
    (P : LimitCone (Discrete.functor K.family)) : P.cone.pt ⟶ P.cone.pt :=
  P.isLimit.lift <| Fan.mk P.cone.pt fun n ↦
    projection P n - projection P (n + 1) ≫ K.transitionMap (Nat.le_succ n)

end

/-- The map between the points of two explicit product cones induced by a morphism of
sequential inverse systems. -/
@[stacks 08TC]
def map {K L : SequentialInverseSystem C}
    (P : LimitCone (Discrete.functor K.family))
    (Q : LimitCone (Discrete.functor L.family)) (f : K ⟶ L) :
    P.cone.pt ⟶ Q.cone.pt :=
  Q.isLimit.lift <| Fan.mk P.cone.pt fun n ↦ projection P n ≫ f.app (op n)

section

variable [Preadditive C]

end

end CategoryTheory.SequentialInverseSystem.Milnor.ProductCone

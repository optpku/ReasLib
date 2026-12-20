/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Definition
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Presentations of Sequential Homotopy Limits

A `HomotopyLimit.Presentation` retains the chosen product cone and all three
morphisms of its Milnor triangle. Consumers can therefore use stable
projections and triangle data without installing or reconstructing a local
product instance.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

universe u v

namespace CategoryTheory.HomotopyLimit

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- An explicit product cone and distinguished Milnor triangle presenting `X` as
a homotopy limit of the sequential inverse system `K`. -/
@[stacks 08TC]
structure Presentation (K : SequentialInverseSystem D) (X : D) where
  /-- The explicitly chosen product cone of the terms of `K`. -/
  product : LimitCone (Discrete.functor K.family)
  /-- The inclusion of the homotopy-limit object into the chosen product. -/
  ι : X ⟶ product.cone.pt
  /-- The connecting morphism from the product to the shift of the homotopy-limit object. -/
  connecting : product.cone.pt ⟶ X⟦(1 : ℤ)⟧
  /-- The Milnor triangle determined by the stored data is distinguished. -/
  distinguished :
    Triangle.mk ι (SequentialInverseSystem.Milnor.ProductCone.difference K product)
      connecting ∈ distTriang D

/-- The `n`th projection of the explicit product stored by a homotopy-limit presentation. -/
def Presentation.projection {K : SequentialInverseSystem D} {X : D}
    (P : Presentation K X) (n : ℕ) : P.product.cone.pt ⟶ K.obj (op n) :=
  SequentialInverseSystem.Milnor.ProductCone.projection P.product n

/-- The canonical comparison from the presented homotopy-limit object to the `n`th stage. -/
@[stacks 08TC]
def Presentation.stageProjection {K : SequentialInverseSystem D} {X : D}
    (P : Presentation K X) (n : ℕ) : X ⟶ K.obj (op n) :=
  P.ι ≫ P.projection n

/-- The distinguished triangle encoded by a homotopy-limit presentation. -/
@[stacks 08TC]
def Presentation.triangle {K : SequentialInverseSystem D} {X : D}
    (P : Presentation K X) : Triangle D :=
  Triangle.mk P.ι
    (SequentialInverseSystem.Milnor.ProductCone.difference K P.product) P.connecting

namespace IsOf

end IsOf

end CategoryTheory.HomotopyLimit

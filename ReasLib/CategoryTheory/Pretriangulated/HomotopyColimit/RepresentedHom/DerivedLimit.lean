/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Milnor.Derived.Canonical
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.RepresentedHom.Cone
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Equiv
import Mathlib.Tactic.CrossRefAttribute

/-!
# The first-derived-limit map for represented Hom

@stack 0CQX

This leaf constructs the map from the product of the shifted represented Hom tower to
`Hom_D(X, L)` and descends it through the canonical Milnor quotient.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

noncomputable section

universe u v

namespace CategoryTheory.HomotopyColimit.RepresentedHom

open SequentialInverseSystem.Milnor.ProductCone

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]

/-- The selected product of the shifted represented Hom tower. -/
@[stacks 0CQX]
abbrev shiftedProduct (K : ℕ ⥤ D) (L : D) : AddCommGrpCat :=
  ∏ᶜ (shiftedTower K L).family

/-- An element of the product of shifted represented Hom groups determines a cocone from the
discrete family of the `K_n` to `L[-1]`. -/
@[stacks 0CQX]
def shiftedProductCocone (K : ℕ ⥤ D) (L : D)
    (x : shiftedProduct K L) : Cocone (Discrete.functor K.obj) :=
  Cocone.mk (L⟦(-1 : ℤ)⟧) <| Discrete.natTrans fun n ↦
    (Pi.π (shiftedTower K L).family n.as) x

/-- The morphism from the stored coproduct to `L[-1]` classified by an element of the shifted
Hom product. -/
@[stacks 0CQX]
def shiftedProductDesc {K : ℕ ⥤ D} {X : D} (P : Presentation K X) (L : D)
    (x : shiftedProduct K L) : P.coproduct.cocone.pt ⟶ L⟦(-1 : ℤ)⟧ :=
  P.coproduct.isColimit.desc (shiftedProductCocone K L x)

/-- The underlying function from the product of shifted represented Hom groups to
`Hom_D(X, L)`: descend to the stored coproduct, move the shift to the source, then precompose
with the connecting morphism. -/
@[stacks 0CQX]
def shiftedProductMap {K : ℕ ⥤ D} {X : D} (P : Presentation K X) (L : D)
    (x : shiftedProduct K L) : X ⟶ L :=
  P.connecting ≫
    ShiftedHom.sourceShiftEquiv P.coproduct.cocone.pt L (-1 : ℤ)
      (shiftedProductDesc P L x)

end CategoryTheory.HomotopyColimit.RepresentedHom

end

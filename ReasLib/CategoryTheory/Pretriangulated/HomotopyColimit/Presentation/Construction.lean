/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Presentation.Definition

@[expose] public section

/-!
# Constructing Telescope Presentations

This leaf turns a distinguished telescope triangle on an explicitly supplied
coproduct cocone into a concrete `HomotopyColimit.Presentation`. A final
compatibility constructor specializes this API to the coproduct selected by a
`HasCoproduct` instance.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated

universe v u

noncomputable section

namespace CategoryTheory.HomotopyColimit

open Limits.Sequential

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]

/-- Build a telescope presentation from a distinguished triangle on an explicitly supplied
coproduct cocone. -/
@[stacks 090Z]
def Presentation.ofTriangle {K : ℕ ⥤ D} {X : D}
    (coproduct : ColimitCocone (Discrete.functor K.obj))
    (toCocone : coproduct.cocone.pt ⟶ X)
    (connecting : X ⟶ coproduct.cocone.pt⟦(1 : ℤ)⟧)
    (h_triangle : Triangle.mk (CoproductCocone.telescopeMap K coproduct)
      toCocone connecting ∈ distTriang D) : Presentation K X where
  coproduct := coproduct
  toCocone := toCocone
  connecting := connecting
  distinguished := h_triangle

/-- Build a telescope presentation from compatible stage legs on an explicitly supplied
coproduct cocone. -/
@[stacks 090Z]
def Presentation.ofLegs {K : ℕ ⥤ D} {X : D}
    (coproduct : ColimitCocone (Discrete.functor K.obj))
    (ι : ∀ n, K.obj n ⟶ X)
    (connecting : X ⟶ coproduct.cocone.pt⟦(1 : ℤ)⟧)
    (h_triangle : Triangle.mk (CoproductCocone.telescopeMap K coproduct)
      (CoproductCocone.desc coproduct ι) connecting ∈ distTriang D) : Presentation K X :=
  Presentation.ofTriangle coproduct (CoproductCocone.desc coproduct ι)
    connecting h_triangle

end CategoryTheory.HomotopyColimit

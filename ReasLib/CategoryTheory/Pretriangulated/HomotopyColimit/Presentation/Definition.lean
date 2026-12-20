/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Definition
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Telescope Presentation Data

The intrinsic predicate `HomotopyColimit.IsOf` merely asserts existence. This
leaf retains the explicit coproduct cocone and telescope triangle needed by
downstream constructions, without installing a local `HasCoproduct` instance.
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

/-- Stacks 090Z: an explicit coproduct cocone and distinguished telescope triangle presenting
`X` as a sequential homotopy colimit of `K`. -/
@[stacks 090Z]
structure Presentation (K : ℕ ⥤ D) (X : D) where
  /-- The explicitly chosen coproduct cocone of the terms of `K`. -/
  coproduct : ColimitCocone (Discrete.functor K.obj)
  /-- The morphism from the chosen coproduct to the presented homotopy-colimit object. -/
  toCocone : coproduct.cocone.pt ⟶ X
  /-- The connecting morphism of the telescope triangle. -/
  connecting : X ⟶ coproduct.cocone.pt⟦(1 : ℤ)⟧
  /-- The telescope triangle determined by the stored coproduct and morphisms is distinguished. -/
  distinguished :
    Triangle.mk (CoproductCocone.telescopeMap K coproduct) toCocone connecting ∈ distTriang D

/-- The `n`th inclusion into the explicit coproduct stored by a telescope presentation. -/
def Presentation.coproductInclusion {K : ℕ ⥤ D} {X : D}
    (P : Presentation K X) (n : ℕ) : K.obj n ⟶ P.coproduct.cocone.pt :=
  CoproductCocone.inclusion P.coproduct n

/-- The canonical map from the `n`th term of a sequential diagram to the object presented as
its homotopy colimit. -/
@[stacks 090Z]
def Presentation.ι {K : ℕ ⥤ D} {X : D}
    (P : Presentation K X) (n : ℕ) : K.obj n ⟶ X :=
  P.coproductInclusion n ≫ P.toCocone

/-- The distinguished telescope triangle encoded by a presentation. -/
@[stacks 090Z]
def Presentation.triangle {K : ℕ ⥤ D} {X : D}
    (P : Presentation K X) : Triangle D :=
  Triangle.mk (CoproductCocone.telescopeMap K P.coproduct) P.toCocone P.connecting

namespace IsOf

end IsOf

end CategoryTheory.HomotopyColimit

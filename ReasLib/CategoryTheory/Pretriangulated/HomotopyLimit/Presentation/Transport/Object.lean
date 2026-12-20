/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Presentation.Definition
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Object Transport of Homotopy-Limit Presentations

This leaf transports an explicit homotopy-limit presentation, and the intrinsic
homotopy-limit predicate, along an isomorphism of the candidate first object.
The chosen product cone is retained unchanged.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

universe u v

namespace CategoryTheory.HomotopyLimit

open SequentialInverseSystem.Milnor

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

namespace Presentation.ObjectIso

/-- The inclusion of a homotopy-limit presentation after replacing its first object by an
isomorphic object. -/
def inclusion {K : SequentialInverseSystem D} {X X' : D}
    (P : Presentation K X) (e : X ≅ X') : X' ⟶ P.product.cone.pt :=
  e.inv ≫ P.ι

/-- The connecting morphism after replacing the first object of a presentation by an
isomorphic object. -/
def connecting {K : SequentialInverseSystem D} {X X' : D}
    (P : Presentation K X) (e : X ≅ X') : P.product.cone.pt ⟶ X'⟦(1 : ℤ)⟧ :=
  P.connecting ≫ (shiftFunctor D (1 : ℤ)).map e.hom

end Presentation.ObjectIso

namespace IsOf

end IsOf

end CategoryTheory.HomotopyLimit

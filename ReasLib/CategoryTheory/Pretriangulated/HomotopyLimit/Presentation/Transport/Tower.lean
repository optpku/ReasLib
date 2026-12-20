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
# Tower Transport of Homotopy-Limit Presentations

This leaf transports an explicit homotopy-limit presentation, and the intrinsic
homotopy-limit predicate, along an isomorphism of sequential inverse systems.
Transport receives the target product cone explicitly, so it reconstructs
neither a product instance nor a selected inverse locally.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

universe u v

namespace CategoryTheory.HomotopyLimit

open SequentialInverseSystem.Milnor

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

namespace Presentation.TowerIso

/-- The inclusion into the target product cone used when transporting a presentation along a
tower isomorphism. -/
def inclusion {K L : SequentialInverseSystem D} {X : D}
    (P : Presentation K X) (Q : LimitCone (Discrete.functor L.family)) (e : K ≅ L) :
    X ⟶ Q.cone.pt :=
  P.ι ≫ ProductCone.map P.product Q e.hom

/-- The connecting morphism from the target product cone used when transporting a presentation
along a tower isomorphism. -/
def connecting {K L : SequentialInverseSystem D} {X : D}
    (P : Presentation K X) (Q : LimitCone (Discrete.functor L.family)) (e : K ≅ L) :
    Q.cone.pt ⟶ X⟦(1 : ℤ)⟧ :=
  ProductCone.map Q P.product e.inv ≫ P.connecting

end Presentation.TowerIso

namespace IsOf

namespace TowerIso

end TowerIso

end IsOf

end CategoryTheory.HomotopyLimit

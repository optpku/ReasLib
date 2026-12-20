/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Presentation.Definition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Diagram Transport of Homotopy-Colimit Presentations

This leaf transports a telescope presentation along an isomorphism of sequential diagrams.
The target coproduct cocone is supplied explicitly, so no `HasCoproduct` instance is needed.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

noncomputable section

universe u v

namespace CategoryTheory.HomotopyColimit

open Limits.Sequential

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

namespace Presentation.DiagramIso

/-- The coproduct-to-cocone map after transporting a presentation to an isomorphic sequential
diagram with an explicitly supplied target coproduct cocone. -/
def toCocone {K L : ℕ ⥤ D} {X : D} (P : Presentation K X) (e : K ≅ L)
    (Q : ColimitCocone (Discrete.functor L.obj)) : Q.cocone.pt ⟶ X :=
  ColimitCocone.Discrete.map Q P.coproduct e.inv.app ≫ P.toCocone

/-- The connecting morphism after transporting a presentation to an isomorphic sequential
diagram with an explicitly supplied target coproduct cocone. -/
def connecting {K L : ℕ ⥤ D} {X : D} (P : Presentation K X) (e : K ≅ L)
    (Q : ColimitCocone (Discrete.functor L.obj)) : X ⟶ Q.cocone.pt⟦(1 : ℤ)⟧ :=
  P.connecting ≫ (ColimitCocone.Discrete.map P.coproduct Q e.hom.app)⟦(1 : ℤ)⟧'

end Presentation.DiagramIso

namespace Presentation.DiagramIso.Selected

end Presentation.DiagramIso.Selected

namespace IsOf

namespace DiagramIso

end DiagramIso

end IsOf

end CategoryTheory.HomotopyColimit

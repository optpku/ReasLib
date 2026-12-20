/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Monoidal.Closed.Dualizable
public import ReasLib.CategoryTheory.InverseSystem.Sequential
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sequential internal-Hom and dual-tensor towers

This leaf owns the inverse system obtained by applying internal Hom contravariantly to a
sequential diagram, the source-facing tensor-dual inverse system, and their canonical comparison.
For dualizable stages the comparison is invertible.  The separate homotopy-colimit leaf uses
this API without making basic tower consumers import pretriangulated infrastructure.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite

noncomputable section

universe u v

namespace CategoryTheory.MonoidalClosed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [MonoidalClosed C]

namespace InternalHom

/-- The inverse system obtained by applying internal Hom into `E` contravariantly to a
sequential diagram `K`. -/
@[stacks 0DJI "sequential internal-Hom inverse system"]
abbrev tower (K : ℕ ⥤ C) (E : C) : SequentialInverseSystem C :=
  K.op ⋙ (internalHom (C := C)).flip.obj E

end InternalHom

namespace Dual

/-- The inverse system `n ↦ E ⊗ dual (K.obj n)` attached to a sequential diagram. -/
@[stacks 0DJI "sequential dual-tensor inverse system",
  stacks 0A0A "dual-tensor inverse system"]
abbrev tensorTower (K : ℕ ⥤ C) (E : C) : SequentialInverseSystem C :=
  InternalHom.tower K (𝟙_ C) ⋙ tensorLeft E

variable [BraidedCategory C]

/-- The canonical morphism from the dual-tensor inverse system to the internal-Hom inverse
system. -/
@[stacks 0DJI "dual-tensor to internal-Hom tower comparison"]
def tensorComparisonHom (K : ℕ ⥤ C) (E : C) :
    tensorTower K E ⟶ InternalHom.tower K E :=
  Functor.whiskerLeft K.op (tensorComparisonNatTrans E)

end Dual

end CategoryTheory.MonoidalClosed

end

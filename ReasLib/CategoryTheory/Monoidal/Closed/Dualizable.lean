/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Monoidal.Closed.Duality
public import ReasLib.CategoryTheory.Monoidal.RightInternalHom.BraidedClosed
public import ReasLib.CategoryTheory.Monoidal.RightInternalHom.Dualizable

/-!
# Dualizable objects in braided closed monoidal categories

@stack 08DQ
@stack 0FPC

This leaf combines explicit exact pairings with the canonical closed-monoidal dual.  It owns
the functorial tensor/internal-Hom isomorphism, invertibility of the canonical tensor and
bidual comparisons, and the induced equivalence on morphisms from the tensor unit.
-/

@[expose] public section

open CategoryTheory.MonoidalCategory

noncomputable section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [BraidedCategory C] [MonoidalClosed C]

namespace ExactPairing

/-- A chosen right dual represents the canonical internal Hom out of the paired object. -/
@[stacks 08DQ "tensor-dual/internal-Hom natural isomorphism"]
def tensorIsoIhom {X Y : C} (p : ExactPairing X Y) :
    tensorRight Y ≅ ihom X :=
  p.rightInternalHomIso (RightInternalHom.ofBraidedClosed (C := C))

end ExactPairing

namespace MonoidalClosed.Dual

end MonoidalClosed.Dual

namespace IsRightDualizable

end IsRightDualizable

end CategoryTheory

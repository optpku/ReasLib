/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Thickening.Hom
public import ReasLib.AlgebraicGeometry.AlgebraicStack.FirstOrderThickening
public import ReasLib.AlgebraicGeometry.AlgebraicStack.TwoFibreProduct
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic

/-!
# Base change of thickenings of algebraic stacks

The chosen 2-fibre product of a thickening of algebraic stacks along an
arbitrary morphism of algebraic stacks is again a thickening, and the
resulting square is a morphism of thickenings. First-order thickenings are
likewise stable under this base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.IsThickening

namespace Hom

end Hom

end AlgebraicGeometry.AlgebraicStack.IsThickening

namespace AlgebraicGeometry.AlgebraicStack.IsFirstOrderThickening

end AlgebraicGeometry.AlgebraicStack.IsFirstOrderThickening

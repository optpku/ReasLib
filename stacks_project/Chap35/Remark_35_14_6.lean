/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AffineSpace.SquareMap
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AffineSpace

variable (k : Type u) [Field k]

#check (AlgebraicGeometry.AffineSpace.squareMap k :
  𝔸(ULift.{u} (Fin 1); Spec (.of k)) ⟶ 𝔸(ULift.{u} (Fin 1); Spec (.of k)))

/- Remark 35.14.6: the coordinate-squaring endomorphism of the affine line over a field
is surjective, flat, and locally of finite presentation over its smooth projection to the
base, but the endomorphism itself is not smooth. -/

end AlgebraicGeometry.AffineSpace

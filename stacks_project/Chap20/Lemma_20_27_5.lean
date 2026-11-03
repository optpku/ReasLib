/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Tensor
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape
open scoped RingedSpaceDerivedPullback RingedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X Y : RingedSpace.{u}}
variable (f : X ⟶ Y)

/-
Lemma 20.27.5 (0FP0): for literal complexes `K` and `M`, the pullback--tensor comparison from
Lemma 20.27.3 can be chosen compatibly with the canonical derived-functor counits.  This is the
cochain-representative specialization of the reusable comparison square.
-/

variable (K M : CochainComplex (Modules Y) ℤ)

end AlgebraicGeometry.RingedSpace

end

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TensorProduct
import StacksCheckRecall

@[expose] public section

/- Definition 20.26.14: for `L : D(𝒪_X)`, the functor `- ⊗ᴸ L` is the canonical fixed-right
derived tensor functor.  Its comparison with the source-facing two-variable tensor is owned in
ReasLib, so the numbered chapter introduces no second derived-functor construction. -/

open AlgebraicGeometry CategoryTheory
open scoped RingedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}
variable (L : ModuleDerived X)

variable (K : ModuleDerived X) (p : ℕ)

end AlgebraicGeometry.RingedSpace

end

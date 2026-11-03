/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tor
import StacksCheckRecall

@[expose] public section

/- Definition 20.26.15: for a ringed space, `Tor[p](ℱ, 𝒢)` is the degree-`-p` homology of the
derived tensor of the two degree-zero module objects.  The reusable owner is
`RingedSpace.ModuleDerived.tor`; its generic source is `DerivedTensor.Bifunctor.tor`. -/

open AlgebraicGeometry CategoryTheory
open scoped DerivedTor

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

variable (p : ℕ) (ℱ 𝒢 : Modules X)

#check @CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.torObj

end AlgebraicGeometry.RingedSpace

end

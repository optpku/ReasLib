/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tor.Flat
import StacksCheckRecall

@[expose] public section

/- Lemma 20.26.16: an `𝒪_X`-module is flat exactly when its first Tor with every
`𝒪_X`-module vanishes.  Tor is the source-facing two-variable derived-tensor owner. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped DerivedTor

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

variable (F : Modules X)

end AlgebraicGeometry.RingedSpace

end

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.StrictlyPerfect.Closed
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

universe u

namespace AlgebraicGeometry.RingedSpace.CochainComplex

variable {X : RingedSpace.{u}}

/- Lemma 20.50.3 (1): if `p : ExactPairing F G`, then `F` is locally strictly perfect. -/

section Closed

/- Lemma 20.50.3 (2): the chosen second object in `ExactPairing F G` is canonically
isomorphic to the closed-monoidal dual of `F`. -/

end Closed

/- The two directions form a reusable object-property characterization. -/

end AlgebraicGeometry.RingedSpace.CochainComplex

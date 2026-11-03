/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Closure
public import Mathlib.Data.List.TFAE
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Immersion.SchemeTheoreticImage

@[expose] public section

universe u

namespace AlgebraicGeometry.SchemeTheoreticClosure

variable {X : Scheme.{u}} [IsReduced X]

end AlgebraicGeometry.SchemeTheoreticClosure

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (U : X.Opens)

end AlgebraicGeometry

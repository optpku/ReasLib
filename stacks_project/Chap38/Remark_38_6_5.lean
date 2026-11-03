/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.CompleteDevissage.Affine
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace ModuleCat

/- Remark 38.6.5 (1): for a finite-type map `f : A →+* B`, a finite `B`-module `N`,
and `q ∈ Spec(B)` lying over `p ∈ Spec(A)`, existence of a complete dévissage of
`Ñ/Spec(B)/Spec(A)` over `p` implies existence of a complete algebraic dévissage of
`N/B/A` over `p`. The converse is not asserted because the latter notion omits the
relative-dimension condition. -/

/- Remark 38.6.5 (2): in the same affine situation, existence of a complete dévissage of
`Ñ/Spec(B)/Spec(A)` at `q` is equivalent to existence of a complete algebraic dévissage
of `N/B/A` at `q`; both at-point notions include the relative-dimension condition. -/

end ModuleCat

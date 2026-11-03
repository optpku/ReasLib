/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.AbsolutelyIntegrallyClosed
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/- Proposition 59.81.5: if `R` is absolutely integrally closed and `M` is a finite
abelian group, then étale cohomology `H^i(Spec R, underline M)` vanishes for all
`i > 0`, where `underline M` is the constant étale sheaf associated to `M`. -/


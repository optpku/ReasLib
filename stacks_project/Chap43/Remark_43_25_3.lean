/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Moving.QuasiProjective
public import ReasLib.AlgebraicGeometry.ChowGroup.Intersection.QuasiProjective
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Moving.RegularLocus
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory Scheme Scheme.IdealSheafData TopologicalSpace
open scoped AlgebraicGeometry BigOperators

noncomputable section

universe u

/- Remark 43.25.3 (1): on a nonsingular quasi-projective variety over an algebraically closed
field, every `r`-cycle is rationally equivalent to an `r`-cycle intersecting a prescribed
`s`-cycle properly. -/

/- Remark 43.25.3 (2): on a nonsingular quasi-projective variety over an algebraically closed
field, the proper intersection of a cycle rationally equivalent to zero with another cycle is
rationally equivalent to zero. -/

/- Remark 43.25.3 (3): for a projective closure `X ⊆ ℙ(V)`, a dimension-`d`
subvariety `Z` of `X.regularOpen`, and finitely many dimension-`d'` subvarieties `T i`
there, an ambient subvariety `C` intersects `X` properly and restricts on the regular locus
to `[Z]` plus a finite integral combination of dimension-`d` subvarieties. -/


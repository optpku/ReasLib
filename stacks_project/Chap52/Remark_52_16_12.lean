/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalCohomology.PrincipalQuotient
public import ReasLib.AlgebraicGeometry.Scheme.LocalCohomology.Serre
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open scoped ENat

noncomputable section

universe u

namespace Module.LocalCohomology

/- Remark 52.16.12 (1): under universal catenarity and Cohen--Macaulay formal
fibers, finiteness of the first two local-cohomology modules of `A/fA` is
equivalent to the strict depth-plus-quotient-dimension inequality. -/

/- Remark 52.16.12 (2): if the quotient `A/fA` satisfies `(S₂)` and every
irreducible component of `V(𝔞)` has codimension at least three in
`Spec(A/fA)`, then the first two local-cohomology modules are finite. -/

end Module.LocalCohomology

end

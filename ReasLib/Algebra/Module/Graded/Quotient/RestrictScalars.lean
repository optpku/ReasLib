/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import ReasLib.Algebra.DirectSum.Decomposition.Transport
public import ReasLib.Algebra.Module.Graded.Quotient
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Homogeneous quotients after restricting scalars

This leaf handles the common situation in which a quotient submodule is defined over a larger
scalar ring, while the grading and the downstream decomposition are recorded over a smaller
scalar ring.  The quotient carriers are canonically equivalent; the component family on the
larger-scalar quotient is the image of the smaller-scalar homogeneous pieces under that
equivalence.
-/

@[expose] public section

open scoped DirectSum

universe u v w w' uA

namespace DirectSum.Decomposition

variable {ι : Type u} [DecidableEq ι]
variable {R : Type v} [Ring R]
variable {S : Type w} [Ring S] [SMul R S]
variable {M : Type w'} [AddCommGroup M] [Module R M] [Module S M]
variable [IsScalarTower R S M]

/-- The componentwise `R`-grading on the quotient by an `S`-submodule.

The quotient map is viewed as `R`-linear, while the submodule remains owned by the larger scalar
ring `S`.  The same-scalar case is `quotientGrading` in the base quotient leaf. -/
@[reducible, stacks 052N "restricted-scalar quotient grading family"]
def quotientGradingRestrictScalars
    (𝒜 : ι → Submodule R M) (P : Submodule S M) :
    ι → Submodule R (M ⧸ P) :=
  fun i ↦ (𝒜 i).map (P.mkQ.restrictScalars R)

namespace quotientRestrictScalars

end quotientRestrictScalars

namespace quotientGradingRestrictScalars

variable {ιA : Type uA} [VAdd ιA ι]
variable [Module R S]

end quotientGradingRestrictScalars

end DirectSum.Decomposition

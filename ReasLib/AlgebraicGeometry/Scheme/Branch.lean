/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.LocalRing.Branches

/-!
# Branch numbers at scheme points

This leaf transports the local-ring branch invariants to the stalk of a
scheme.  It has no normalization or field-extension assumptions, so both
specialized layers build on this one.
-/

@[expose] public section

open AlgebraicGeometry

universe u v

noncomputable section

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- The branch number of `X` at `x` is the branch number of the local ring
`X.presheaf.stalk x`. -/
@[stacks 0C38 "branch number at a scheme point"]
abbrev branchNumberAt
    (x : X) (Ah : Type v) [CommRing Ah] [Algebra (X.presheaf.stalk x) Ah]
    [IsHenselizationOf (X.presheaf.stalk x) Ah] : ℕ∞ :=
  branchNumber (X.presheaf.stalk x) Ah

/-- The geometric branch number of `X` at `x` is the geometric branch number
of the local ring `X.presheaf.stalk x`. -/
@[stacks 0C38 "geometric branch number at a scheme point"]
abbrev geometricBranchNumberAt
    (x : X) (Ash : Type v) [CommRing Ash]
    [Algebra (X.presheaf.stalk x) Ash]
    [IsStrictHenselizationOf (X.presheaf.stalk x) Ash] : ℕ∞ :=
  geometricBranchNumber (X.presheaf.stalk x) Ash

end AlgebraicGeometry.Scheme

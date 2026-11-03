/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.Principal

/-!
# Weil divisor class groups of algebraic spaces

The Weil divisor class group of a locally Noetherian integral algebraic space is
the quotient of the group of Weil divisors by the subgroup of principal Weil
divisors. Notation: Cl(X).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} (X : AlgebraicSpace S)
variable [IsLocallyNoetherian X] 

end AlgebraicGeometry.AlgebraicSpace

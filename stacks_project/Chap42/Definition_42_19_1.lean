/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.ChowGroup
import stacks_project.Chap42.Situation_42_7_1
import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction

open AlgebraicGeometry

universe u v

section

variable {S X : Scheme.{u}} (p : X ⟶ S)
variable [UniversallyCatenary S] [LocallyOfFiniteType p]
variable (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ)

/- Definition 42.19.1 (1): A locally finite family of rational functions on integral closed
subschemes of relative dimension `k + 1` determines a rational boundary in `Z_k(X)`. -/

/- Definition 42.19.1 (2): A degree-`k` cycle is rationally equivalent to zero precisely when it
is such a locally finite boundary. -/

/- Definition 42.19.1 (3): Two degree-`k` cycles are rationally equivalent when their difference
is rationally equivalent to zero. -/

/- Definition 42.19.1 (4): `CH_k(X)` is the quotient of `Z_k(X)` by rational equivalence. -/

end

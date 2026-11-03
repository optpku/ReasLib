/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RootsOfUnity.AlgebraicSpace
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry CategoryTheory CategoryTheory.MonObj

/- Example 78.7.2 (Roots of unity as a group algebraic space) (1): for a morphism
B ⟶ S as in Section 78.3 and n with NeZero n, the group algebraic space of nth
roots of unity over B is the explicit positive-index product presheaf. -/

/- The structure morphism of the product carrier is the first projection. -/

/- The product carrier is characterized by its two projections. -/

/- Example 78.7.2 (Roots of unity as a group algebraic space) (2): the functor sending
a scheme T over B to the subgroup of nth roots of unity in Γ(T.left, ⊤) is
represented by the relative group object, via homMulEquiv. -/

/- The scheme μₙ n over S is RootsOfUnity.baseChange n S, see Example 39.5.2. -/


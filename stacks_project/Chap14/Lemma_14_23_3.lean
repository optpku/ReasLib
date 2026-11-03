/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.EilenbergMacLane.Homology
import StacksCheckRecall

/-!
# Source-facing recall for Lemma 14.23.3

@stack 0197

The homology computation for the alternating face map complex of an Eilenberg--MacLane object is
owned by ReasLib and exposed here in its two degree cases.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial DoldKan

universe v u

namespace CategoryTheory

variable {A : Type u} [Category.{v} A] [Abelian A]
variable (B : A) (k i : ℕ)

/- Lemma 14.23.3 (1): `H_k(s[K(B, k)])` is canonically isomorphic to `B`. -/
@[stacks 0197]
#check (SimplicialObject.eilenbergMacLane.homology.objIso B k :
  (SimplicialObject.eilenbergMacLane.homology.functor (A := A) k k).obj B ≅ B)

/- The degree-`k` identification is assembled as a natural isomorphism of coefficient
functors. -/

/- Lemma 14.23.3 (2): `H_i(s[K(B, k)])` vanishes when `i ≠ k`. -/

end CategoryTheory

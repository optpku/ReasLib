/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.LinearSystem
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.VectorSpace
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Example 27.21.2 (Projective space of a vector space): for a field `k` and a `k`-vector
space `V`, its projective space is `Proj(SymmetricAlgebra k V)`. -/

/- In dimension `n + 1`, the projective scheme of a vector space is isomorphic to standard
projective `n`-space. -/

/- The projective scheme of a vector space represents invertible quotients of its associated
module sheaf over `Spec(k)`. -/

/- A `k`-point over `Spec(k)`, expressed as a lift of the identity, is equivalent to a compatible
quotient-isomorphism class of the module sheaf associated to `V`. -/

/- The linear quotient attached to a `k`-point is surjective. -/

/- The target of the quotient attached to a `k`-point is one-dimensional. -/

/- A generating linear map to the sections of an invertible module determines a lift over
`Spec(k)`, hence a morphism to the projective scheme of `V`. -/

/- The canonical construction pulls the fixed actual Serre sheaf O(1) back to L. Both the
comparison morphism and its inverse have explicit local coefficient formulas. -/

/- The actual canonical section v/1 is carried to psi(v), fixing the symmetric coordinates. -/

/- A generating subspace of global sections induces the corresponding projective morphism. -/

/- A chosen basis identifies the induced morphism with the corresponding homogeneous-coordinate
morphism and gives the commutative comparison diagram. -/


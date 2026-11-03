/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.SplitConic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.MinimalModel
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.SplitConic
open scoped AlgebraicGeometry

noncomputable section

universe u

section Construction

variable (R : Type u) [CommRing R] (π : R)

/- The conic is the projective spectrum of its explicitly graded coordinate quotient. -/

/- The quotient-induced inclusion realizes the conic as a closed subscheme of the plane. -/

/- The two graded maps are the coordinate substitutions specified by the conic equation. -/

/- The coordinate projections extend to total morphisms over the coefficient ring. -/

end Construction

section Degeneration

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (π : R) [Fact (Irreducible π)]

/- The special fibre is the scheme-theoretic union of its two explicit components. -/

/- Each component is a projective line over the residue field. -/

/- The components are exceptional curves of the first kind. -/

/- Each projection contracts the opposite component to the specified closed point. -/

/- Each projection identifies the retained component with the target special fibre. -/

/- Each projection identifies the generic fibre with that of the projective line. -/

/- The common target is a minimal model over the discrete valuation ring. -/

/- Example 55.10.3: the two marked contractions are not intertwined by any target
isomorphism, giving nonunique minimal models in genus zero. -/

end Degeneration

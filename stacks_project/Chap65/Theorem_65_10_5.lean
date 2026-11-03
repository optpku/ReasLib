/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf.Presentation
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.PreRelation

/- Theorem 65.10.5: let `S` be a scheme, let `U` be a scheme over `S`, and let
`j = (s, t) : R ⟶ U ×_S U` be an étale equivalence relation on `U` over `S`. Then the
fppf quotient sheaf `U/R` is an algebraic space, and the canonical map `U ⟶ U/R`
is étale and surjective, giving a presentation of `U/R`. -/

/- The fppf quotient sheaf `U/R` has representable diagonal. -/

/- The canonical map `U ⟶ U/R` is étale and surjective in the sense of
Definition 65.5.1. -/

/- The canonical map `U ⟶ U/R` is relatively representable with respect to
`uliftYoneda`. -/

/- The canonical map `U ⟶ U/R` is representable and étale with respect to
`uliftYoneda`. -/

/- Represented pullbacks of the canonical map `U ⟶ U/R` are surjective morphisms of
schemes over `S`. -/

/- The canonical map `U ⟶ U/R` is étale-locally surjective. -/

/- The data `(U, P, U ⟶ U/R)` is a presentation of `U/R` at the `uliftYoneda`/sheaf
layer: `P` is an étale equivalence relation, the atlas is étale and étale-locally
surjective, and the two projections of `P` form the kernel pair of the atlas. -/

end AlgebraicGeometry.Scheme.PreRelation

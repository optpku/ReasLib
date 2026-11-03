/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.HenselianPair
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

/- Theorem 59.82.7 (Gabber). Let `(A, I)` be a henselian pair. Set
`X = Spec A` and `Z = Spec (A ⧸ I)`. For any torsion abelian sheaf `F` on
`X_étale` the restriction morphism
`etaleCohomologyRestrict (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) F q`
is an isomorphism
`etaleCohomology X F q ≅ etaleCohomology Z (F|_Z) q` for every `q`. -/

end AlgebraicGeometry.Scheme.Etale

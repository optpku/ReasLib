/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Dualizing.Duality
import StacksCheckRecall

@[expose] public section
open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open scoped DerivedCategory.CohomologyIn
universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.IsDualizingComplex
variable {S : Scheme.{u}} {X : AlgebraicSpace S} [IsLocallyNoetherian X]

/- Lemma 86.2.4 (1): a dualizing complex on a locally Noetherian algebraic space has coherent cohomology. -/

/- Lemma 86.2.4 (2): derived internal Hom into a dualizing complex is an anti-equivalence. -/

/- Lemma 86.2.4 (3): the canonical bidual transformation is an isomorphism. -/

section
variable [IsQuasiCompact X]

/- Lemma 86.2.4 (4): under quasi-compactness, duality exchanges bounded-below and bounded-above complexes. -/

/- Lemma 86.2.4 (5): under quasi-compactness, duality is an anti-equivalence on bounded coherent complexes. -/

end

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.IsDualizingComplex

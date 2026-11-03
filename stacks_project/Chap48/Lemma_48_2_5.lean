/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Duality
import StacksCheckRecall

@[expose] public section
open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open scoped DerivedCategory.CohomologyIn
universe u

namespace AlgebraicGeometry.Scheme.IsDualizingComplex
variable {X : Scheme.{u}} [IsLocallyNoetherian X]
variable [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
variable [BraidedCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
variable (H : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace))
variable (K : RingedSpace.ModuleDerived X.toRingedSpace)

/- Lemma 48.2.5 (1): a dualizing complex on a locally Noetherian scheme has coherent cohomology. -/

/- Lemma 48.2.5 (2): derived internal Hom into a dualizing complex is an anti-equivalence. -/

/- Lemma 48.2.5 (3): the canonical bidual transformation is an isomorphism. -/

section
variable [CompactSpace X]

/- Lemma 48.2.5 (4): under quasi-compactness, duality exchanges bounded-below and bounded-above complexes. -/

/- Lemma 48.2.5 (5): under quasi-compactness, duality is an anti-equivalence on bounded coherent complexes. -/

end

end AlgebraicGeometry.Scheme.IsDualizingComplex

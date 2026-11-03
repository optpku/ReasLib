/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.IdealQuotient.ClosedImmersion
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

/- Reusable predicate and specification for comparing any realization of an associated closed
subspace. -/
#check LocallyRingedSpace.ClosedSubspace.IsAssociated
#check LocallyRingedSpace.ClosedSubspace.IsAssociated.idealSheafIso

/- Definition 26.4.4: quotienting the structure sheaf by a locally generated ideal gives its
associated closed subspace, together with the canonical inclusion into the ambient space. -/

/- Concrete presentation and computation API for the canonical ideal quotient. -/

#check LocallyRingedSpace.IdealSubobject.IsLocallyGeneratedBySections


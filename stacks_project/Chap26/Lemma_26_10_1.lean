/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.ClosedImmersion.Scheme
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.IdealSubobject.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject.Quasicoherent
import StacksCheckRecall

@[expose] public section

namespace AlgebraicGeometry

/- Lemma 26.10.1 (1): a closed subspace of a scheme has a compatible scheme presentation. -/

/- Lemma 26.10.1 (2): the kernel ideal of a closed immersion into a scheme is quasi-coherent. -/

/- Lemma 26.10.1 (3): over any affine open, the closed immersion is the spectrum of the quotient
by its intrinsic affine-open kernel ideal. -/
#check LocallyRingedSpace.Hom.IsOpenRestriction

#check LocallyRingedSpace.Hom.AffineOpen.restrictedMap

/- Lemma 26.10.1 (4): on an affine open the kernel ideal sheaf is the tilde sheaf of its
intrinsic affine-open kernel ideal. -/

/- The affine-chart restriction is an instance-producing bridge into the generic quotient API. -/
#check LocallyRingedSpace.Hom.kernelIdealOnOpen
#check LocallyRingedSpace.Hom.affineOpenKernelIdeal
#check LocallyRingedSpace.Hom.AffineChart.restrictedMap

#check LocallyRingedSpace.Hom.AffineQuotient.comparison

/- Generic restriction of a kernel ideal sheaf is reusable infrastructure for the affine
calculation, but is not a separate clause of Lemma 26.10.1. -/

/- Lemma 26.10.1, in particular: an ideal sheaf is locally generated exactly when it is
quasi-coherent. -/

end AlgebraicGeometry

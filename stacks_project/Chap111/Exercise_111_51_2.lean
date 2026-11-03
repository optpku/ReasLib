/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.AffineScheme.IntegerPlane
import ReasLib.AlgebraicGeometry.Scheme.Module.BasicOpenTorsion
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.AffinePlaneInt

/- Exercise 111.51.2 (1): if `F` is a quasi-coherent module on `affinePlaneInt` whose
restriction to the standard affine open `affinePlaneInt.basicOpen coordX` is zero, then every
global section `s` of `F` is killed by some power of `coordX`. -/

/- Exercise 111.51.2 (2): without quasi-coherence, vanishing of the restriction to
`affinePlaneInt.basicOpen coordX` does not force every global section to be killed by a power
of `coordX`. -/

end AlgebraicGeometry.AffinePlaneInt

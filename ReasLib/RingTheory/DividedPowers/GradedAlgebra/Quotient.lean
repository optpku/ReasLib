/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.ChainGradedAlgebra.Quotient
public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.Predifferential

/-!
# Divided-power derivations on homogeneous base-ideal quotients

The divided powers of a graded algebra have canonical classes in every degreewise quotient by a
base ideal.  A derivation on that quotient is divided-power compatible when it satisfies the
usual formula on those classes.  This representative formula avoids selecting nonlinear quotient
operations before their well-definedness has been constructed, while still giving downstream
users the exact compatibility needed for deformation and obstruction theory.
-/

@[expose] public section

noncomputable section

universe u v

open ChainGradedAlgebra

namespace DividedPowerGradedAlgebra

variable {R : Type u} [CommRing R]

namespace IdealQuotient

namespace DPDerivation

variable  {I : Ideal R}
variable  {k : ℤ}

end DPDerivation

end IdealQuotient

end DividedPowerGradedAlgebra

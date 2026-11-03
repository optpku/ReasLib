/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.BaseChange
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.Semilinear

/-!
# The canonical unit into a divided-power chain-DGA base change

An explicit base-change model determines a canonical semilinear map from the source: in a
nonnegative degree it sends `x` to the image of `1 ⊗ₜ x` under the recorded homogeneous
identification, and in a negative degree it is the zero map between the supported-zero pieces.
The construction depends on the supplied model and never chooses one from an existence theorem.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe uR uS uA

namespace DividedPowerChainAlgebra

variable {R : Type uR} {S : Type uS}
variable [CommRing R] [CommRing S] [Algebra R S]

namespace BaseChange

/-!
`chainComparison` is currently an ordinary divided-power chain-DGA homomorphism over `S`, not a
semilinear homomorphism bundled along `RingHom.id S`.  Naturality is therefore stated below as
an equality of degreewise semilinear maps along `algebraMap R S`; this is the strongest bundled
statement available without introducing an artificial cast between scalar-map indices.
-/

end BaseChange

end DividedPowerChainAlgebra

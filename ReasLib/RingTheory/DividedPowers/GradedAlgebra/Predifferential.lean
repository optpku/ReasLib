/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.DirectSum.NonnegGradedAlgebra.Chain
public import ReasLib.Algebra.Homology.ChainGradedAlgebra.Predifferential
public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.Category

/-!
# Predifferentials on divided-power graded algebras

Divided-power compatibility belongs to a graded algebra equipped with a predifferential; it does
not require the predifferential to square to zero.  This is the natural layer for deformation
lifts, where the lifted differential generally has nonzero square.  Genuine divided-power chain
algebras are specializations carrying an additional square-zero law.
-/

@[expose] public section

noncomputable section

universe u v

open ChainGradedAlgebra

namespace DividedPowerGradedAlgebra

variable {R : Type u} [CommRing R]

namespace PreservesDP

end PreservesDP

namespace Predifferential

end Predifferential

namespace DPDerivation

variable  {k : ℤ}

end DPDerivation

end DividedPowerGradedAlgebra

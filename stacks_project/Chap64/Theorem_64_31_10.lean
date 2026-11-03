/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Deformation

/-!
# Fixed-determinant finiteness and unrestricted flatness

The uploaded source is preserved. The local correction recorded here restricts
only the finite-over-`ℤ_[ℓ]` assertion to universal deformations with the same
arbitrary continuous determinant lift in every test algebra. The fixed-
determinant flatness companion is retained, while unrestricted flatness and
characteristic-zero lifting remain unrestricted.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
open Deformation IsLocalRing Matrix Matrix.GeneralLinearGroup

universe u

namespace AlgebraicGeometry.SchemeOverField

/- Theorem 64.31.10 (1). A universal deformation with a fixed continuous determinant is finite over `ℤ_[ℓ]`. -/

/- A universal deformation with a fixed continuous determinant is flat over `ℤ_[ℓ]`. -/

/- Theorem 64.31.10 (2). An unrestricted universal deformation is flat over `ℤ_[ℓ]`. -/

/- An unrestricted universal deformation admits a coefficient-compatible continuous lift to `AlgebraicClosure ℚ_[ℓ]`. -/

end AlgebraicGeometry.SchemeOverField

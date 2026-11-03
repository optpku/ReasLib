/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Complex
import StacksCheckRecall

/-!
# Complexes and short exact sequences of first-order thickenings

The ideal-module complex condition determines a canonical trivialization of the first
thickening. Short exactness is short exactness of the reversed ideal-module row.
-/

open CategoryTheory
open scoped AlgebraicGeometry

universe u

section

open AlgebraicGeometry.RingedSpace.IsFirstOrderThickening

variable {X X₁ X₂ X₃ : AlgebraicGeometry.RingedSpace.{u}}
variable {i₁ : X ⟶ X₁} {i₂ : X ⟶ X₂} {i₃ : X ⟶ X₃}
variable [AlgebraicGeometry.RingedSpace.IsFirstOrderThickening i₁]
variable [AlgebraicGeometry.RingedSpace.IsFirstOrderThickening i₂]
variable [AlgebraicGeometry.RingedSpace.IsFirstOrderThickening i₃]

/- Remark 91.4.9 (1) A sequence of first-order thickenings is a complex when the
induced ideal-module arrows ℐ₃ ⟶ ℐ₂ ⟶ ℐ₁ compose to zero. -/

/- Remark 91.4.9 (2) A complex determines a canonical trivialization π : X₁ ⟶ X
of the first thickening, and the composite factors as π ≫ i₃. -/

/- Remark 91.4.9 (3) A sequence of first-order thickenings is short exact when
the ideal-module row 0 ⟶ ℐ₃ ⟶ ℐ₂ ⟶ ℐ₁ ⟶ 0 is short exact. -/

end

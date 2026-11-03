/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.NodalModel.Power.Resolution
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.NodalModel

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (π : R) [Fact (Irreducible π)]

/- Example 55.14.1 (1): the exponent-zero nodal model is smooth over `Spec R`. -/

variable (n : ℕ)

/- Example 55.14.1 (2): every nodal model `xy = π ^ n` is at worst nodal of relative
 dimension one over `Spec R`. -/

/- Example 55.14.1 (3): the exponent-one nodal model is regular. -/

/- Example 55.14.1 (4): for exponent greater than one, `x` and `y` do not generate the
 distinguished maximal ideal `(π, x, y)`. -/

/- Example 55.14.1 (5): a nodal model of exponent greater than one is not regular. -/

/- Example 55.14.1 (6): after `n / 2` successive blowups at singular closed points, the
 terminal model is regular and remains at worst nodal over `Spec R`. -/

end AlgebraicGeometry.NodalModel

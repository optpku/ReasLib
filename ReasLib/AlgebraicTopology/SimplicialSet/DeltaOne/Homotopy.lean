/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialSet.DeltaOne.Order
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Canonical homotopies of the simplicial interval

Pointwise maximum contracts `Δ[1]` toward its final vertex, while pointwise minimum expands it
from its initial vertex. The underlying maps are owned by the order-theoretic leaf; this module
packages their endpoint laws as reusable `SSet.Homotopy` data.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

noncomputable section

universe u

namespace SSet.deltaOne

namespace max.map

end max.map

namespace max

end max

namespace min.map

end min.map

namespace min

end min

end SSet.deltaOne

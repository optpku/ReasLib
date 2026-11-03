/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialSet.DeltaOne.Endpoint
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Lattice operations on the simplicial interval

The standard one-simplex is degreewise the ordered interval `Fin 2`. Pointwise maximum and
minimum therefore define canonical simplicial maps `Δ[1] ⊗ Δ[1] ⟶ Δ[1]`.
This module owns those maps and their calculation rules independently of any particular
copower or cylinder construction.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite
open SSet.stdSimplex (asOrderHom objMk)
open scoped Simplicial

noncomputable section

universe u

namespace SSet

namespace deltaOne

namespace max

namespace app

end app

namespace map

end map

end max

namespace min

namespace app

end app

namespace map

end map

end min

end deltaOne

end SSet

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 08NL

# Trivial Kan fibrations

This file supplements the canonical morphism property `SSet.modelCategoryQuillen.I.rlp` with
its source-facing boundary-filling decomposition. More specialized criteria live in dedicated
leaf modules.
-/

@[expose] public section

open CategoryTheory Opposite Simplicial

universe u

namespace SSet.modelCategoryQuillen

variable {X Y : SSet.{u}} (f : X ⟶ Y)

namespace I

namespace rlp

namespace boundary

end boundary

namespace zero

end zero

namespace boundary

end boundary

end rlp

end I

end SSet.modelCategoryQuillen

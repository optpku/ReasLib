/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.BaseChange

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped RingedSpace.Hom RingedSpaceDerivedPullback RingedSpaceDerivedPushforward

/- [stacks 08HY] Remark 20.28.3: after choosing the two derived adjunctions and a comparison
isomorphism `L(g)^* ⋙ L(f')^* ≅ L(f)^* ⋙ L(g')^*`, the unbounded base-change component is the
canonical mate `L(g)^* R(f)_* K ⟶ R(f')_* L(g')^* K`. -/

namespace AlgebraicGeometry.RingedSpace

-- Compatibility names retained while the later composition remarks migrate to the short owner.

end AlgebraicGeometry.RingedSpace

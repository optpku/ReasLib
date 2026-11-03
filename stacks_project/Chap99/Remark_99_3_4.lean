/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.HomFunctor.BaseChange

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

/- Remark 99.3.4: in Situation 99.3.1, for a morphism `φ : B' ⟶ B` of algebraic
spaces over `S`, set `X' = X ×_B B'` and write `F'`, `G'` for the pullbacks of
`F`, `G` to `X'`. The Hom functor of `(f' : X' ⟶ B', F', G')` on schemes over
`B'` satisfies `Hom(F', G')(T) ≃ Hom(F, G)(T)` when a scheme `T` over `B'` is
viewed as a scheme over `B` via `T ⟶ B' ⟶ B`. -/

end AlgebraicGeometry.AlgebraicSpace.Modules

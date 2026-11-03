/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.SpreadingOut
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

universe u

namespace AlgebraicGeometry.SpreadingOut

/- Lemma 29.42.4 (1): if `Y` is locally of finite type over `S`, then two `S`-morphisms
`f, g : X ⟶ Y` with the same value at `x` and induced stalk map agree near `x`. -/

/- Lemma 29.42.4 (2): the same uniqueness conclusion holds when `X` is integral. -/

/- Lemma 29.42.4 (3): the same uniqueness conclusion holds when `X` is locally Noetherian. -/

/- Lemma 29.42.4 (4): the same uniqueness conclusion holds when `X` is reduced with finitely
many irreducible components. -/

/- Lemma 29.42.4 (5): compatible local stalk maps spread out when `Y` is locally of finite
presentation over `S`. -/

/- Lemma 29.42.4 (6): the same existence conclusion holds when `Y` is locally of finite type
over `S` and `X` is integral. -/

/- Lemma 29.42.4 (7): the same existence conclusion holds when `Y` is locally of finite type
over `S` and `X` is locally Noetherian. -/

/- Lemma 29.42.4 (8): the same existence conclusion holds when `Y` is locally of finite type
over `S` and `X` is reduced with finitely many irreducible components. -/

end AlgebraicGeometry.SpreadingOut

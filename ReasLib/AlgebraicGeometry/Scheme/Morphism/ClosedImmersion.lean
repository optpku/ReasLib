/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Factorization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Factorization through closed immersions

For a reduced source, factorization through an arbitrary closed immersion is detected purely by
containment of the set-theoretic range. The canonical lift itself is owned by Mathlib's
`IsClosedImmersion.lift`; this file supplies the range-recognition API.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.IsClosedImmersion

end AlgebraicGeometry.IsClosedImmersion

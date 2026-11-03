/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.Descent
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 37.64.7: if `X ⟶ Y ⟶ Z` has `X ⟶ Y` flat and surjective and the
diagonal `pullback.diagonal (X ⟶ Z)` is flat, then the diagonal of `Y ⟶ Z` is
flat. -/


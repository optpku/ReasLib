/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
import StacksCheckRecall

open AlgebraicGeometry

universe u

/- Lemma 29.52.3: for a locally finite-type morphism `f : X ⟶ S` to a universally catenary
scheme and a dimension function `δ : S → ℤ`, the function
`x ↦ δ (f x) + (f.residueFieldTrdegAt x : ℤ)` is a dimension function on `X`. -/


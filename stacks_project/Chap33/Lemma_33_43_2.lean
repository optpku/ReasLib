/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Proper.PuncturedOpen
import StacksCheckRecall

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 33.43.2: Let `X` be a separated, irreducible scheme of dimension `> 0` over a field
`k`. Let `x ∈ X` be a closed point. The open subscheme `X \ {x}` is not proper over `k`. -/


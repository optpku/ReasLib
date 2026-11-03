/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberCycleFamily.ClosedSubscheme.Operations
import StacksCheckRecall

/-!
# Compatibility of associated closed-subscheme cycle families

The associated fibrewise cycle family of a closed subscheme of bounded fibre
dimension commutes with base change, restriction, and flat pullback.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/- Lemma 62.5.5: the associated fibrewise cycle family of a closed subscheme
of fibre dimension at most `r` commutes with arbitrary cartesian base change. -/

/- Lemma 62.5.5: the associated fibrewise cycle family of a closed subscheme
of fibre dimension at most `r` commutes with restriction to compatible opens. -/

/- Lemma 62.5.5: the associated fibrewise cycle family of a closed subscheme
of fibre dimension at most `r` commutes with flat pullback of relative dimension
`e`, shifting the dimension bound and cycle degree by `e`. -/

end AlgebraicGeometry.Scheme.Hom

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Size
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Cardinal AlgebraicGeometry

universe u

/- Lemma 3.9.5: the size of a scheme is bounded by the index cardinal and the sizes
of its open covering subschemes, with the authorized countable-cardinal floor for
arbitrary, including empty, index types. -/


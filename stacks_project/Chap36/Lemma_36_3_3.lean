/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Limit.Truncation
import StacksCheckRecall

open CategoryTheory

universe u

/- Lemma 36.3.3: if `E` has quasi-coherent cohomology, then every compatible map from
`E` to a derived limit of its canonical lower-truncation tower `n ↦ τ≥(-n) E` is an
isomorphism. -/


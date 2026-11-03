/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Cohomology.Noetherian
import StacksCheckRecall

@[expose] public section

universe u

/- Lemma 47.15.2: over a Noetherian commutative ring, if `K` and `L` have finite
cohomology modules in every degree and `L` has finite injective dimension, then
`RHom_A(K, L)` has finite cohomology modules in every degree. -/


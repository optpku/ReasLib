/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.FiniteLocallyFree
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

/- Lemma 51.12.3: if a power of `J` annihilates the degree-`p` cohomology of the
structure sheaf on `Spec(A) \ V(I)`, then some power of `J`, depending on `F`, annihilates
the degree-`p` cohomology of every finite locally free module sheaf `F` on that open. -/


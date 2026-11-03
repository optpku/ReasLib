/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.FiniteProjective.Trace
public import ReasLib.CategoryTheory.Filtration.Derived.Perfect.Trace
import StacksCheckRecall

open CategoryTheory
open scoped FilteredObject.Finite Ring

universe u

/- Lemma 64.11.1 (Additivity). Let `K` be a perfect object of `DF(ModuleCat Λ)` and
`f` an endomorphism of `K` in `DF`. Then `Tr(f|_K)`, the perfect-complex trace
`DerivedCategory.IsPerfect.traceNatural` of `(Forget.canonicalLift _).map f` in `Λ♮`,
equals `∑ᶠ p, Tr(f|_{gr^p K})`, the finsum of the traces of the induced maps
`(GradedPiece.canonicalLift _ p).map f` on associated graded pieces. -/


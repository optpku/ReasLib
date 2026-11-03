/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.FiniteLengthQuotient
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Pretriangulated

universe u

/- Lemma 47.16.9: if `I` is a finite-length ideal contained in the maximal ideal of a
Noetherian local ring `A`, then derived coextension of a normalized dualizing complex to
`A ⧸ I` is normalized dualizing and, after restriction to `D(A)`, occurs in a distinguished
triangle with `ModuleCat.single0 (ModuleCat.of A (I →ₗ[A] E))`. -/


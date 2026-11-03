/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Completion.Support
import StacksCheckRecall

@[expose] public section

open CategoryTheory DerivedCategory

noncomputable section

universe u

/- Lemma 47.12.5: if `A` is `I`-adically complete, degree-zero cohomology of the
derived `I`-adic completion of `RΓ_Z(M)` is the filtered union of the admissible
`J'`-primary components of `M`. -/


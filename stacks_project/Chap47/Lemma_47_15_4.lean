/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Equivalence
import StacksCheckRecall

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped DerivedCategory.CohomologyIn

universe u

/- Lemma 47.15.4: an A-linear self-equivalence of the bounded derived category of finitely
generated modules over a Noetherian commutative ring sends the regular object to a
tensor-invertible object in the ambient derived category. -/


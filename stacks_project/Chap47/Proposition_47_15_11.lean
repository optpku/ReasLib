/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.EssentiallyFiniteType
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u

/- Proposition 47.15.11: if a Noetherian commutative ring has a dualizing complex,
then every essentially finite type algebra over it has a dualizing complex. -/


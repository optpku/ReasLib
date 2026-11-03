/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.BaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 47.9.3: for a finitely generated ideal `I`, local cohomology commutes
functorially with derived extension of scalars along any ring homomorphism `f`, with
the support over `B` defined by `I.map f`. -/


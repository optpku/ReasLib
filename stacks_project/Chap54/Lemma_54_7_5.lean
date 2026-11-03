/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Modification.Cohomology
public import stacks_project.Chap54.Situation_54_7_1

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TopCat.Sheaf
open TopCat.Sheaf.Cohomology

universe u

/- Lemma 54.7.5: in Situation 54.7.1, if `X` is normal and `A` is Nagata, then
the restriction map `H¹(X, 𝒪_X) ⟶ H¹(f⁻¹(U), 𝒪_X)` to the inverse image of the
punctured spectrum is injective. -/


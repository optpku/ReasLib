/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.SquareZeroRealization
import StacksCheckRecall

/-!
# First-order thickenings from square-zero algebras on algebraic spaces

A locally surjective square-zero extension of `𝒪_X` on `X_étale` with quasi-coherent
kernel is realized by a first-order thickening over the base.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open SheafOfModules.RingedSite
open AlgebraicGeometry.AlgebraicSpace.SquareZeroExtension

universe u

/- Lemma 76.9.7: A locally surjective square-zero extension of the étale structure sheaf
with quasi-coherent kernel and a compatible base-algebra structure is realized by a
first-order thickening over the base, with an isomorphism compatible with both the
surjection and the base-algebra structure. -/


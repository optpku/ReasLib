/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.RelativeConditions.InheritedFromTarget
import StacksCheckRecall

/-!
# Object-level recovery of property (β), decent, and reasonable algebraic spaces

If `Y` has property (ω) and a morphism `f : X ⟶ Y` of algebraic spaces has relative
(ω), for `ω` among property (β), decent, and reasonable, then `X` has (ω).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.ObjectProperty

universe u

open AlgebraicGeometry.AlgebraicSpace

/- Lemma 68.17.5 (1): If `Y` has property (β) and `f : X ⟶ Y` has property (β),
then `X` has property (β). -/

/- Lemma 68.17.5 (2): If `Y` is decent and `f : X ⟶ Y` is decent, then `X` is
decent. -/

/- Lemma 68.17.5 (3): If `Y` is reasonable and `f : X ⟶ Y` is reasonable, then
`X` is reasonable. -/


/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiberDegree.BaseChange
import StacksCheckRecall

/-!
# Base change of universally bounded fibres

Universally bounded fibres of a morphism from a scheme to an algebraic space are
preserved by base change along a representable morphism of algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 68.3.3: Let `S` be a scheme. Let `Y ⟶ X` be a representable morphism of
algebraic spaces over `S`. Let `U ⟶ X` be a morphism from a scheme to `X`. If the
fibres of `U ⟶ X` are universally bounded, then the fibres of `U ×_X Y ⟶ Y` are
universally bounded.

Representability of `g : Y ⟶ X` makes the represented pullback `hg.pullback f` a
scheme over `S`, so the definition applies to
`hg.fst f : ofOver (hg.pullback f) ⟶ Y`. -/

/- A fixed numerical bound on fibre degrees is preserved by represented base change. -/

/- Universal fibre boundedness is preserved along an arbitrary represented pullback
square in `AlgebraicSpace S`. -/

end AlgebraicGeometry.AlgebraicSpace

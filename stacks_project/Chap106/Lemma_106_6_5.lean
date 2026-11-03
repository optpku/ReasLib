/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Lift.EtaleLocalExistence
import StacksCheckRecall

/-!
# Étale-local cartesian smooth lifts along thickenings

A smooth morphism from an algebraic space to an algebraic stack admits an étale
covering by 2-cartesian smooth lifts across a thickening.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.Lift

/- Lemma 106.6.5. Let `iX : X ⟶ X'` be a thickening of algebraic stacks. Let
`W` be an algebraic space and let `x : W.toGroupoids ⟶ X` be a smooth
morphism. There exists an étale covering `{Wi ⟶ W}` and, for each `i`, a
2-cartesian square `Wi ⟶ Wi'` over `X ⟶ X'` with `Wi' ⟶ X'` smooth.

The covering arrows are `(ξ i).a : (ξ i).U ⟶ W`, the top arrows of the
squares are `(ξ i).i : (ξ i).U ⟶ (ξ i).U'`, the smooth maps `Wi' ⟶ X'` are
`(ξ i).x'`, and the square 2-cells are `(ξ i).α`. -/

/- An étale covering by lift objects consists of étale maps `a`, smooth maps
`x'`, 2-cartesian cones, and a jointly surjective family on points of `W`. -/

end AlgebraicGeometry.AlgebraicStack.Lift

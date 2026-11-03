/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.EtaleNeighborhood.Cofiltered
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 66.19.3 (1): for a scheme `S`, an algebraic space `X` over `S`, and a geometric point
`xbar` of `X`, the category of étale neighborhoods of `xbar` is cofiltered. -/

section

variable {S : Scheme.{u}} {X : AlgebraicSpace S} (xbar : GeometricPoint X)

/- Lemma 66.19.3 (2): any two étale neighborhoods of a geometric point of an algebraic space
admit a third mapping to both. -/

/- Lemma 66.19.3 (3): any two parallel morphisms of étale neighborhoods of a geometric point of
an algebraic space can be equalized by a further neighborhood. -/

end

/- Lemma 66.19.3 (4): given any étale neighborhood of a geometric point of an algebraic space,
there is a morphism from an étale neighborhood whose underlying object is a scheme. -/


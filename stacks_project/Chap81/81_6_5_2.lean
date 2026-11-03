/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pushout.EtaleCube
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- 81.6.5.2: For a triple (V, U', φ) with U = U' ×_{X'} X and
G(V, U', φ) = V ⨿_U U', a chosen étale scheme presentation yields a commutative
cube with vertices U, U', V, G(V, U', φ) and scheme vertices U1, U1', V1,
G1(V1, U1', φ1). The side faces are cartesian, the front and back faces are
pushouts, and the northeast arrows — in particular G1 ⟶ G — are surjective
étale. In the shared cube, C.X1 = U1, C.X1' = U1', C.Y1' = G1, and
C.πY' is the map G1 → G. The additional pullback square specifies U1 = V1 ×_Y X. -/


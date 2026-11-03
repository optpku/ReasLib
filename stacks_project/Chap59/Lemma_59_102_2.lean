/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ph.EtaleComparison

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open scoped MorphismOfTopoiIn

noncomputable section

universe u

/- Lemma 59.102.2 (1): for a morphism `f : X ⟶ Y` in `(Sch/S)ₚₕ`, the
comparison between big `ph` and big étale sheaves is a commutative square of
functors. -/

/- Lemma 59.102.2 (2): after composing the big comparison with the canonical
big-to-small étale direct images, the resulting square is commutative; its
vertical functors are the source's `a_X` and `a_Y`. -/

end

end

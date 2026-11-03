/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.EtaleComparison
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open scoped MorphismOfTopoiIn

noncomputable section

universe u

/-!
The printed formula for `a_Y` has an `X` subscript typo; the well-typed
composite uses `epsilon_Y` followed by `pi_Y` on the `Y` side.
-/

/- Lemma 59.100.2 (1): for a morphism `f : X ⟶ Y` over `S`, the big fppf and
big étale direct-image functors form a commutative square. -/

/- Lemma 59.100.2 (2): after composing the fppf-to-big-étale comparison with
the small-to-big étale morphisms, the resulting direct-image square commutes. -/

end

end

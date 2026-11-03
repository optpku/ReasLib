/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.HomFunctor.ClosedImmersion

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

/- Lemma 99.3.7: if `i : X' ⟶ X` is a closed immersion of algebraic spaces over `B`,
`F` is a quasi-coherent `𝒪_X`-module, and `G'` is a quasi-coherent `𝒪_{X'}`-module,
then `Hom(F, i_* G')` and `Hom(i^* F, G')` are canonically identified as functors on
`(Sch/B)`. -/

/- Pointwise form of the closed-immersion identification of Hom functors: at a scheme
over `B`, the two base-changed Hom-types are equivalent. -/

end AlgebraicGeometry.AlgebraicSpace.Modules

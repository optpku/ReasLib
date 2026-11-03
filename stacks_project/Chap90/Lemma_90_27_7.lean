/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Groupoid.Presentations
import StacksCheckRecall

/-!
# Uniqueness of minimal smooth prorepresentable presentations

Presentations of a category cofibered in groupoids over `C_Λ` by minimal
smooth prorepresentable groupoids in functors are unique up to isomorphism.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor

noncomputable section

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.GroupoidInFunctors

/- Lemma 90.27.7: let `F` be a category cofibered in groupoids over
`ArtinianLocalAlgCat Λ k`. If there exist presentations of `F` by
minimal smooth prorepresentable groupoids in functors `G` and `H`, then
`G` and `H` are isomorphic. -/

end CategoryTheory.GroupoidInFunctors

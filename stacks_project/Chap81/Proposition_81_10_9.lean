/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.FormalGlueing.Equivalence
import StacksCheckRecall

/-!
# Proposition 81.10.9

In Situation 81.10.6, the canonical glueing functor `QCoh X ⥤ category f i`
is an equivalence of categories, with quasi-inverse the reverse kernel functor.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.QCoh
namespace FormalGlueing

/- Proposition 81.10.9 (1): In Situation 81.10.6 the functor sending `F` to
`(F|_U, f^* F, can)` is an equivalence `QCoh X ⥤ category f i`. -/

/- Proposition 81.10.9 (2): In Situation 81.10.6 the quasi-inverse of this
glueing functor is the reverse functor sending `(H, G, φ)` to
`kernel (j_* H ⊞ f_* G ⟶ (f ∘ j')_* (G|_V))`. -/

/- The unit of `functor ⊣ reverse` is an isomorphism (the source map `α`). -/

/- The counit of `functor ⊣ reverse` is an isomorphism (the source maps `β`
and `γ`). -/

end FormalGlueing
end AlgebraicGeometry.AlgebraicSpace.QCoh

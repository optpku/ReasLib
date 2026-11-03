/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.TorsionDirectImage
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Sheaf

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

/- Lemma 59.78.2 (1): if `f : X ⟶ Y` is quasi-compact and quasi-separated and
`F` is a torsion abelian sheaf on `X_étale`, then `Rⁿ f_* F` is a torsion
abelian sheaf on `Y_étale` for every `n`. -/

/- Lemma 59.78.2 (2): if `f : X ⟶ Y` is quasi-compact and quasi-separated and
`K ∈ D⁺(X_étale)` has torsion cohomology sheaves, then `Rf_* K` is an object of
`D⁺(Y_étale)` whose cohomology sheaves are torsion abelian sheaves. -/

end AlgebraicGeometry.Scheme.Etale

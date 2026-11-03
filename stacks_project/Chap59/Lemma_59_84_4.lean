/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Curve.ConstantExtensionByZero

@[expose] public section

open AlgebraicGeometry CategoryTheory GrothendieckTopology

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Etale

/- Lemma 59.84.4 (1): for a Noetherian ring `Λ`, a finite `Λ`-module `M` annihilated by an
integer `n > 0`, an algebraically closed field `k`, a separated finite-type `k`-scheme
`X` of dimension at most one, and an open immersion `j : U ⟶ X.left`, the étale
cohomology of `j_!` of the constant sheaf of `M` is a finite `Λ`-module whenever `n`
is a unit in `k`. -/

/- Lemma 59.84.4 (2): for a Noetherian ring `Λ`, a finite `Λ`-module `M` annihilated by an
integer `n > 0`, an algebraically closed field `k`, a separated finite-type `k`-scheme
`X` of dimension at most one, and an open immersion `j : U ⟶ X.left`, the étale
cohomology of `j_!` of the constant sheaf of `M` is a finite `Λ`-module whenever `X`
is proper over `k`. -/

end AlgebraicGeometry.Scheme.Etale

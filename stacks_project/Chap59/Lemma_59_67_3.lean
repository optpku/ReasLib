/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.ProP
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Sheaf

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

/- Lemma 59.67.3: for a prime `ℓ` and `n > 0`, a field `K` with separable
closure `Ksep`, `G = Gal(Ksep/K)`, and a maximal pro-`ℓ` subgroup `H ⊆ G`
with corresponding extension `L = IntermediateField.fixedField H`, vanishing of
`H^q_étale(Spec K, F)` for all `q ≥ n` and every locally `ℓ`-power torsion abelian
étale sheaf `F` is equivalent to vanishing of
`H^n_étale(Spec L, constant ZMod ℓ)`. -/

end AlgebraicGeometry.Scheme.Etale

end

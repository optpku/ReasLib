/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap59.Lemma_59_100_7
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.EtaleCohomologyComparison
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.FppfEtale
open CategoryTheory.GrothendieckTopology
open CategoryTheory.Sheaf

noncomputable section

universe u

/- Lemma 59.100.8 (1): for a scheme `X` and an abelian sheaf `F` on `X_étale`, étale
cohomology `H^q(X_étale, F)` agrees with fppf cohomology `H^q_fppf(X, a_X⁻¹ F)`. -/

/- Lemma 59.100.8 (2): for a scheme `X` and `K ∈ D⁺(X_étale)`, étale hypercohomology
`H^q(X_étale, K)` agrees with fppf hypercohomology `H^q_fppf(X, a_X⁻¹ K)`. -/

/- Lemma 59.100.8 (3): for a scheme `X` and an abelian group `A`, étale cohomology of
the constant sheaf with value `A` agrees with fppf cohomology of the constant sheaf
with value `A`. -/

end

end

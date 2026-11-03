/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ph.Cohomology
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.PhComparison
open CategoryTheory.GrothendieckTopology
open CategoryTheory.Sheaf

noncomputable section

universe u

/- Lemma 59.102.7 (1): for a scheme `X` and a torsion abelian sheaf `F` on `X_étale`,
étale cohomology `H^q(X_étale, F)` agrees with ph-cohomology `H^q_ph(X, a_X⁻¹ F)`. -/

/- Lemma 59.102.7 (2): for a scheme `X` and `K ∈ D⁺(X_étale)` with torsion cohomology
sheaves, étale hypercohomology `H^q(X_étale, K)` agrees with ph-hypercohomology
`H^q_ph(X, a_X⁻¹ K)`. -/

/- Lemma 59.102.7 (3): for a scheme `X` and a torsion abelian group `A`, étale
cohomology of the constant sheaf with value `A` agrees with ph-cohomology of
the constant sheaf with value `A`. -/

end

end

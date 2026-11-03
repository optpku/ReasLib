/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ph.EtaleComparison
import StacksCheckRecall

@[expose] public section

/-!
Lemma 59.102.4 (0F0I) is the concrete ph/étale comparison package on `Over S`.
The reusable owner is `AlgebraicGeometry.Scheme.PhComparison.situation`, with
coefficient family `torsionPiInverseImage` and morphism class `properOver`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.GrothendieckTopology
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.PhComparison

universe u i

/- Lemma 59.102.4 (1): proper morphisms in `Over S` admit pullbacks. -/
@[stacks 0F0I]
#check (AlgebraicGeometry.Scheme.PhComparison.properOver_hasPullbacks :
    ∀ (S : Scheme.{u}),
    (properOver S).HasPullbacks)

/- Lemma 59.102.4 (1): proper morphisms in `Over S` are stable under base change. -/

/- Lemma 59.102.4 (2): inverse image preserves the torsion `π⁻¹` coefficient family. -/

/- Lemma 59.102.4 (3): torsion `π⁻¹` coefficients are sheaves for the ph topology. -/

/- Lemma 59.102.4 (4): higher direct images along proper morphisms preserve `A'_X`. -/

/- Lemma 59.102.4 (5): ph coverings admit étale refinements by proper morphisms. -/

/- Lemma 59.102.4: the five source clauses are packaged by the concrete comparison situation. -/

end

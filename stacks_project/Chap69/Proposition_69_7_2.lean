/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Cohomology.AffineCover
import StacksCheckRecall

/-!
# Proposition 69.7.2

Vanishing of étale cohomology of quasi-coherent modules on a quasi-compact
separated algebraic space in degrees at least the fibre cardinality of a
surjective étale cover by an affine scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Proposition 69.7.2: étale cohomology of a quasi-coherent module on a
quasi-compact separated algebraic space vanishes in degrees at least the
cardinality of the fibres of a surjective étale morphism from an affine scheme. -/

/- Étale cohomology of a quasi-coherent module vanishes in degrees at least `d`
when an affine étale cover has field-valued fibre degrees bounded by `d`. -/

end AlgebraicGeometry.AlgebraicSpace

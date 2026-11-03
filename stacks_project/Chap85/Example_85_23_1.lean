/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Cohomology.Affine
import StacksCheckRecall

/-!
# Example 85.23.1

Let `S` be a scheme and `X` an algebraic space over `S`. On the ringed site
`C = spacesEtaleSite X` with structure sheaf `spacesStructureSheaf X`
(the sheaf given by `U ↦ Γ(U, O_U)`), let `A_U` be the quasi-coherent
`O_U`-modules. With `B = Ob(C)`, `d_V = 0`, and `Cov_V` the affine covering
families in `spacesEtalePrecoverage`, the assumptions (1), (2), (3) of
section 85.23 hold.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules

universe u

/- Example 85.23.1 (1): restriction along an étale morphism preserves quasi-coherence,
in particular along the underlying morphisms of the spaces-étale site. -/

/- Example 85.23.1 (2): quasi-coherence is local for every spaces-étale covering family. -/

/- Example 85.23.1 (3): every object admits an affine covering family. -/

/- Example 85.23.1 (3): affine coverings are cofinal among spaces-étale coverings. -/

/- Example 85.23.1 (3): the cohomological bound is zero on every member of an affine
covering, for every quasi-coherent module on the covered object. -/


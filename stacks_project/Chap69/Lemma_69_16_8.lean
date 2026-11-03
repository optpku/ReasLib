/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Cohomology.AffineCriterion
import StacksCheckRecall

/-!
# Lemma 69.16.8

A Noetherian algebraic space with vanishing `H¹` on every coherent module is an
affine scheme.
-/

@[expose]
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 69.16.8: let `S` be a scheme and let `X` be a Noetherian algebraic space over
`S`. If `H¹(X, F) = 0` for every coherent `𝒪_X`-module `F`, then `X` is an affine
scheme. -/

/- On a Noetherian algebraic space, vanishing of `H¹` on every coherent module
implies vanishing of `H¹` on every quasi-coherent module. -/

end AlgebraicGeometry.AlgebraicSpace

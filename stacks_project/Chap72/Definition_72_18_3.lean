/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Intersection.Number
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `higherDirectImage` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `higherDirectImage`.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

/- Definition 72.18.3: for a field `k`, a proper algebraic space `X` over `k`, a
closed immersion `i : Z ⟶ X` of dimension `d`, and invertible `𝒪_X`-modules
`L 0, …, L (d - 1)`, the intersection number `(L 0 ⋯ L (d - 1) · Z)` is the
coefficient of `n 0 ⋯ n (d - 1)` in the numerical polynomial
`n ↦ χ(X, i_* 𝒪_Z ⊗ L 0^{⊗ n 0} ⊗ ⋯ ⊗ L (d - 1)^{⊗ n (d - 1)}) =
χ(Z, L 0^{⊗ n 0} ⊗ ⋯ ⊗ L (d - 1)^{⊗ n (d - 1)} |_ Z)`.
The equal-factor case is written `(L^d · Z)`. -/


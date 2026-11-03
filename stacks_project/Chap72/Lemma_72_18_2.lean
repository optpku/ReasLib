/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Cohomology.EulerCharacteristic.Components
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.MonoidalCategory TopologicalSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open AlgebraicGeometry.AlgebraicSpace.Modules.TensorPower
open scoped AlgebraicGeometry BigOperators

noncomputable section

universe u

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `higherDirectImage` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `higherDirectImage`.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

/- Lemma 72.18.2: let `k` be a field, let `X` be a proper algebraic space over `k`, let `F`
be a coherent `𝒪_X`-module, and let `L 1, …, L r` be invertible `𝒪_X`-modules. Let
`d = dim(Supp(F))`, let `Z i ⊂ X` be the irreducible components of `Supp(F)` of dimension
`d`, let `x̄ i` be a geometric generic point of `Z i`, and set
`m i = length_{𝒪_{X, x̄ i}}(F_{x̄ i})`. Then
`n ↦ χ(X, F ⊗ L 1^{⊗ n 1} ⊗ ⋯ ⊗ L r^{⊗ n r}) - ∑ i m i χ(Z i, L 1^{⊗ n 1} ⊗ ⋯ ⊗ L r^{⊗ n r} |_ Z i)`
is a numerical polynomial in `n 1, …, n r` of total degree `< d`. -/


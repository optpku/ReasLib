/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Cohomology.IdealPower
public import ReasLib.Algebra.Module.IdealPower.Submodule.Tensor

/-!
# Generation bounds for ideal-power cohomology

Affine-base cohomology of the products `I^n F` carries a named multiplication map
`I^(n-c) ⊗ H^p(X, I^c F) ⟶ H^p(X, I^n F)` and a transition
`H^p(X, I^(n+m) F) ⟶ H^p(X, I^n F)`. A generation bound is a single `c`
making multiplication surjective for `n ≥ c` and sending transition images into
`I^(m-c) H^p(X, I^n F)` for `m ≥ c`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open AlgebraicGeometry.AlgebraicSpace.Modules.IdealPowerCohomology
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u

variable {A : Type u} [CommRing A]
variable {X : AlgebraicSpace (Spec (CommRingCat.of A))}

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `higherDirectImage` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `cohomologyOver`.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

namespace AlgebraicGeometry.AlgebraicSpace.Modules.IdealPowerCohomology

end AlgebraicGeometry.AlgebraicSpace.Modules.IdealPowerCohomology

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.BaseChange.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Product

/-!
# Generic fibers of algebraic spaces over affine bases

The fibre product `Spec K ×_{Spec R} X` of an algebraic space `X` over `Spec R`
along an algebra map `R → K` is the chosen representative of the generic fiber
`X_K`, with projections to `X` and to `Spec K`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.GenericFiber

/-- The algebraic space `Spec K` over `Spec R` associated to a commutative algebra
`K` over `R`. -/
abbrev specOver (R K : Type u) [CommRing R] [CommRing K] [Algebra R K] :
    AlgebraicSpace (Spec (CommRingCat.of R)) :=
  ofOver (Over.mk (Scheme.AffineBaseChange.specMap R K))

/-- `specOver R K` is the represented algebraic space of `Spec K ⟶ Spec R`. -/
theorem specOver_eq (R K : Type u) [CommRing R] [CommRing K] [Algebra R K] :
    specOver R K = ofOver (Over.mk (Scheme.AffineBaseChange.specMap R K)) :=
  rfl

end AlgebraicGeometry.AlgebraicSpace.GenericFiber

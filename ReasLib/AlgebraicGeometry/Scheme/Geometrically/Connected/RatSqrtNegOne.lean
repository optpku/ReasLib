/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Product.Counterexample

/-!
# The complex base change of `Spec(ℚ(i))`

This file identifies the complex base change of the concrete affine scheme
`Spec(ℚ(i))` with two copies of `Spec(ℂ)` and records the resulting failure of
geometric connectedness over `ℚ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits CommRingCat
open scoped TensorProduct

namespace AlgebraicGeometry.RatSqrtNegOne

/-- The complex base change of the structure morphism `Spec(ℚ(i)) ⟶ Spec(ℚ)`. -/
abbrev complexBaseChange : Scheme :=
  pullback ratSqrtNegOneToSpecRat (Spec.map (ofHom (algebraMap ℚ ℂ)))

/-- The tensor-product ring `ℂ ⊗[ℚ] ℚ(i)`. -/
abbrev complexTensor : Type :=
  ℂ ⊗[ℚ] ratSqrtNegOne

/-- The affine scheme with coordinate ring `ℂ ⊗[ℚ] ℚ(i)`. -/
abbrev complexTensorSpec : Scheme :=
  Spec (.of complexTensor)

/-- The complex base change of `Spec(ℚ(i))` is the spectrum of `ℂ ⊗[ℚ] ℚ(i)`. -/
noncomputable def complexBaseChangeIsoSpec :
    complexBaseChange ≅ complexTensorSpec :=
  pullbackSpecIso ℚ ratSqrtNegOne ℂ ≪≫
    Scheme.Spec.mapIso
      (Algebra.TensorProduct.comm ℚ ratSqrtNegOne ℂ).symm.toRingEquiv.toCommRingCatIso.op

end AlgebraicGeometry.RatSqrtNegOne

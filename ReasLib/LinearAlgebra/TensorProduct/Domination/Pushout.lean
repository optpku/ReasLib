/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import ReasLib.LinearAlgebra.TensorProduct.Domination
public import ReasLib.LinearAlgebra.TensorProduct.PushoutQuotient
public import ReasLib.LinearAlgebra.UniversallyInjective
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import ReasLib.Algebra.Homology.ShortComplex.UniversallyExact.Criteria

/-!
# Tensor-kernel domination and pushouts

@stack 0AUM
@stack 059D

The tensor-specific pushout kernel calculation lives in
`ModuleCat.PushoutQuotient.injective_pushoutInr_rTensor_iff`. This file applies that reusable
criterion to tensor-kernel domination and records the finite-presentation factorization theorem.
-/

@[expose] public section

open CategoryTheory Limits

universe u v

namespace LinearMap.Dominates

variable {R : Type u} [CommRing R]
variable {M N P : Type v}
variable [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]
variable [AddCommGroup P] [Module R P]

end LinearMap.Dominates

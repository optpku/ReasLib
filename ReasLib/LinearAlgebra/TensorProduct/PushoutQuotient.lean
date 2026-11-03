/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import ReasLib.Algebra.Category.ModuleCat.PushoutQuotient
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor products and explicit module pushouts

@stack 0AUM

This file is the tensor-product companion to `ModuleCat.PushoutQuotient`. It describes the kernel
of the right pushout leg after tensoring and packages the resulting injectivity criterion for both
the explicit quotient and the categorical pushout.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace ModuleCat.PushoutQuotient

variable {R : Type u} [CommRing R]
variable {M N P : Type v}
variable [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]
variable [AddCommGroup P] [Module R P]
variable {Q : Type w} [AddCommMonoid Q] [Module R Q]

end ModuleCat.PushoutQuotient

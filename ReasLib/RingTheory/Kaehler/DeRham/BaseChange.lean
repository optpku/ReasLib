/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Module.DifferentialOperator.DeRham
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import Mathlib.RingTheory.Kaehler.TensorProduct

/-!
# Base Change of de Rham Differential Families

The standard Kähler comparison transports exterior-form differential families
from `Ω[A' ⊗[A] B⁄A']` to `(A' ⊗[A] B) ⊗[B] Ω[B⁄A]`.  The right tensor-product
algebra is selected through its opt-in scope, keeping this owner free of a
second global algebra instance.

@stack 0H8Y
-/

@[expose] public section

open scoped TensorProduct Algebra.TensorProduct.Right
open DifferentialOperator.DeRham

universe u

namespace KaehlerDifferential.DeRham

variable {A A' B : Type u} [CommRing A] [CommRing A'] [CommRing B]
variable [Algebra A A'] [Algebra A B]

/-- The universal derivation after transport through the Kähler base-change
comparison. -/
@[stacks 0H8Y]
noncomputable def baseChangeDerivation :
    Derivation A' (A' ⊗[A] B) ((A' ⊗[A] B) ⊗[B] Ω[B⁄A]) :=
  (KaehlerDifferential.tensorKaehlerEquiv A A' B (A' ⊗[A] B)).symm.toLinearMap.compDer
    (KaehlerDifferential.D A' (A' ⊗[A] B))

end KaehlerDifferential.DeRham

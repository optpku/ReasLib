/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.RingTheory.Kaehler.DeRham.Connection
public import ReasLib.LinearAlgebra.TensorProduct.RightModule

/-!
# Scalar extension for connection coefficients

For an algebra `B'` over `B`, the coefficient inclusion `Connection.coeffInclude`
sends `m` to `m ⊗ 1` in `M ⊗[B] B'`.

Open `TensorProduct.Right` to use the action on the second tensor factor.
Use `exteriorPower.form.moduleOfScalarTower` to restrict scalars on form terms.
-/

@[expose] public section

open scoped TensorProduct

namespace Connection

variable {B B' M : Type*} [CommSemiring B] [CommSemiring B'] [Algebra B B']
variable [AddCommMonoid M] [Module B M]

/-- The coefficient inclusion sends `m` to `m ⊗ₜ[B] 1`. -/
def coeffInclude : M →ₗ[B] M ⊗[B] B' :=
  (TensorProduct.mk B M B').flip 1

@[simp] theorem coeffInclude_apply (m : M) :
    coeffInclude (B' := B') m = m ⊗ₜ[B] (1 : B') := rfl

end Connection

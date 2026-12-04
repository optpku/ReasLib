/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Kaehler.DeRham.Connection
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.Module.TransferInstance

/-!
# Scalar extension for connection coefficients

For a ring map `B → B'`, this file gives `M ⊗[B] B'` its `B'`-module structure,
with scalars acting by multiplication on the second tensor factor. The map
`Connection.coeffInclude` sends `m` to `m ⊗ 1`.

The scalar-tower instances let exterior forms over `B'` and their tensors with the
extended coefficient module be viewed as `B`-modules.
-/

@[expose] public section

open scoped TensorProduct
open CategoryTheory TensorProduct

universe u v

namespace Connection

variable {A : Type u} [CommRing A]
variable {B : Type v} [CommRing B] [Algebra A B]
variable {A' : Type u} [CommRing A']
variable {B' : Type v} [CommRing B'] [Algebra A' B'] [Algebra B B']
variable {Ω : Type v} [AddCommGroup Ω] [Module B Ω] [Module A Ω] [IsScalarTower A B Ω]
variable {Ω' : Type v} [AddCommGroup Ω'] [Module B' Ω'] [Module A' Ω'] [IsScalarTower A' B' Ω']
variable [Module B Ω'] [IsScalarTower B B' Ω']
variable {M : Type v} [AddCommGroup M] [Module B M]

/-- Extension of scalars acts on the coefficient factor, transported across tensor symmetry. -/
noncomputable instance baseChangeModule : Module B' (M ⊗[B] B') :=
  (TensorProduct.comm B M B').toAddEquiv.module B'

/-- The coefficient-factor action extends the original `B`-action. -/
instance baseChangeModule_scalarTower : IsScalarTower B B' (M ⊗[B] B') :=
  (TensorProduct.comm B M B').isScalarTower (A := B')

/-- The scalar-tower action on each exterior-form term restricts scalars along `B → B'`. -/
instance moduleRestrictScalars_form (p : ℕ) : Module B (exteriorPower.form B' Ω' p) :=
  exteriorPower.form.moduleOfScalarTower (A := B) (B := B') (M := Ω') p

/-- The scalar action on extended coefficients induces a restricted action on form tensors. -/
noncomputable instance moduleRestrictScalars_baseChangeTensor (p : ℕ) :
    Module B ((M ⊗[B] B') ⊗[B'] exteriorPower.form B' Ω' p) :=
  TensorProduct.leftModule

/-- The coefficient inclusion sends `m` to `m ⊗ₜ[B] 1`. -/
def coeffInclude : M →ₗ[B] M ⊗[B] B' :=
  (TensorProduct.mk B M B').flip 1

/-- Extended scalars multiply the coefficient factor of a pure tensor. -/
theorem baseChangeModule_smul_tmul (scalar : B') (m : M) (coefficient : B') :
    scalar • (m ⊗ₜ[B] coefficient) = m ⊗ₜ[B] (scalar * coefficient) := by
  change (TensorProduct.comm B M B').symm
      (scalar • (TensorProduct.comm B M B' (m ⊗ₜ[B] coefficient))) = _
  simp [TensorProduct.smul_tmul']

variable {D : Derivation A B Ω} {δ : DifferentialOperator.DeRham.Family A B Ω}
variable {D' : Derivation A' B' Ω'} {δ' : DifferentialOperator.DeRham.Family A' B' Ω'}

end Connection

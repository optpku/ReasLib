/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Module.PrincipalParts.Basic
public import ReasLib.LinearAlgebra.TensorProduct.RightModule
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Diagonal-Ideal Presentation of Principal Parts

This leaf presents principal parts as a quotient of `S ⊗[R] M` by powers of
the diagonal ideal.  The tensor-product action is supplied by the scoped
right-factor model; no chapter-specific action or instance is recreated here.

@stack 0H90
-/

@[expose] public section

universe u

noncomputable section

open scoped TensorProduct TensorProduct.Right

namespace PrincipalParts.Diagonal

section

variable {R S M : Type u}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]

/-- The `S`-linear tensor lift `s ⊗ m ↦ s • [m]` into principal parts. -/
abbrev tensorToPrincipalParts (k : ℕ) :
    S ⊗[R] M →ₗ[S] PrincipalParts.module R S M k :=
  TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.id : S →ₗ[S] S).smulRight
      (universalDifferential (R := R) (S := S) (M := M) k))

end

end PrincipalParts.Diagonal

end

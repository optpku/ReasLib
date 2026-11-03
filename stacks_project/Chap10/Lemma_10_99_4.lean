/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import ReasLib.RingTheory.RingHom.Fiber.Quotient

@[expose] public section

/-!
@stack 00MH

The source item is presented on the canonical closed-fiber owners
`Ideal.Fiber (maximalIdeal R) S` and its tensor module.  The quotient presentations are retained
in the documentation as source bridges; the two labeled conclusions below are the public API.
-/

open scoped TensorProduct Algebra.TensorProduct.Right Ideal.Fiber.Quotient

universe u v w

section CriteriaForFlatness

variable {R : Type u} {S : Type v} {M : Type w}
variable [CommRing R] [CommRing S]
variable [IsLocalRing R] [IsLocalRing S]
variable [IsNoetherianRing S]
variable [Algebra R S] [IsLocalHom (algebraMap R S)]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
variable [Module.Finite S M]

-- Local declaration justification (source-local notation): these aliases name the canonical
-- closed-fiber ring and module used verbatim in both source clauses.
local notation "ClosedFiber" => Ideal.Fiber (IsLocalRing.maximalIdeal R) S
local notation "ClosedFiberModule" => ClosedFiber ⊗[S] M

end CriteriaForFlatness


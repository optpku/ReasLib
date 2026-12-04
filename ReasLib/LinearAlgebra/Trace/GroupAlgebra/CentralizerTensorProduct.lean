/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.Trace.GroupAlgebra.TensorProduct
public import ReasLib.RepresentationTheory.MonoidAlgebra.Restriction

/-!
# Group-algebra traces and centralizer actions

This module re-exports the setup for group traces of tensor endomorphisms over mixed
coefficient rings. It also re-exports scalar restriction from a monoid algebra to the
group algebra of the kernel and on to subgroup algebras, including the linear action
of a monoid element over its centralizer algebra.
-/

@[expose] public section

open Ring LinearMap.FiniteProjective TensorProduct
open scoped MonoidAlgebra TensorProduct Ring
open MonoidAlgebra

noncomputable section

universe u v w x p m

namespace LinearMap.FiniteProjective

variable {A : Type u} {Λ : Type v} {G : Type w} {Γ : Type x} {P : Type p} {M : Type m}
variable [CommRing A] [Ring Λ] [Algebra A Λ] [Group G] [Monoid Γ] [Finite G]
variable (S : NatMonoidExtension G Γ)
variable [AddCommGroup P] [Module A P] [Module (A[G]) P] [Module (A[Γ]) P]
variable [IsScalarTower A (A[G]) P] [IsScalarTower A (A[Γ]) P]
variable [Module.Finite (A[G]) P] [Module.Projective (A[G]) P]
variable [IsRestrictionAlongInl A S P]
variable [AddCommGroup M] [Module A M] [Module Λ M] [IsScalarTower A Λ M]
variable [Module (Λ[G]) M] [Module (Λ[Γ]) M]
variable [IsScalarTower Λ (Λ[G]) M] [IsScalarTower Λ (Λ[Γ]) M]
variable [Module.Finite Λ M] [Module.Projective Λ M]
variable [IsRestrictionAlongInl Λ S M]

end LinearMap.FiniteProjective

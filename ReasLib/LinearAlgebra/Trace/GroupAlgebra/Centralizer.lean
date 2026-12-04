/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.Trace.GroupAlgebra
public import ReasLib.RepresentationTheory.MonoidAlgebra.Restriction

/-!
# Group-algebra traces and centralizer actions

This module re-exports the finite-projective group-algebra trace, which uses the
coefficient at the group identity modulo commutators. It also re-exports scalar
restriction along monoid extensions and to subgroup algebras, including the
resulting action by elements of the centralizer.
-/

@[expose] public section

open Ring
open scoped MonoidAlgebra Ring
open MonoidAlgebra

noncomputable section

universe u v w x

namespace LinearMap.FiniteProjective

variable {Λ : Type u} {G : Type v} {Γ : Type w}
variable [Ring Λ] [Group G] [Monoid Γ] [Finite G]
variable (S : NatMonoidExtension G Γ) (P : Type x)
variable [AddCommGroup P] [Module (Λ[Γ]) P] [Module (Λ[G]) P] [Module Λ P]
variable [IsScalarTower Λ (Λ[G]) P] [IsScalarTower Λ (Λ[Γ]) P]
variable [Module.Finite (Λ[G]) P] [Module.Projective (Λ[G]) P]
variable [Module.Finite Λ P] [Module.Projective Λ P]
variable [IsRestrictionAlongInl Λ S P]

end LinearMap.FiniteProjective

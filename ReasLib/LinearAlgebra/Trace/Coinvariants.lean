/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Nat.Hom
public import ReasLib.LinearAlgebra.Trace.GroupAlgebra
public import ReasLib.RepresentationTheory.Coinvariants
public import ReasLib.RepresentationTheory.MonoidAlgebra.Restriction

/-!
# Traces of natural-number actions on coinvariants

The degree-one action descends to coinvariants independently of its chosen lift.
Its trace is a sum of centralizer traces indexed by kernel-group conjugacy classes.
-/

@[expose] public section

noncomputable section

universe u v w x

open Ring
open scoped MonoidAlgebra Ring

namespace LinearMap.FiniteProjective

variable {Λ : Type u} {G : Type v} {Γ : Type w}
variable [Ring Λ] [Group G] [Monoid Γ] [Finite G]
variable (S : NatMonoidExtension G Γ) (P : Type x)
variable [AddCommGroup P] [Module (Λ[Γ]) P] [Module (Λ[G]) P] [Module Λ P]
variable [Module.Finite (Λ[G]) P] [Module.Projective (Λ[G]) P]

end LinearMap.FiniteProjective

namespace MonoidAlgebra.Coinvariants

variable {Λ : Type u} {G : Type v} {Γ : Type w}
variable [Ring Λ] [Group G] [Monoid Γ]
variable (S : NatMonoidExtension G Γ) (P : Type x)
variable [AddCommGroup P] [Module (Λ[Γ]) P] [Module (Λ[G]) P] [Module Λ P]
variable [IsScalarTower Λ (Λ[G]) P]
variable [IsScalarTower Λ (Λ[Γ]) P] [IsRestrictionAlongInl Λ S P]

end MonoidAlgebra.Coinvariants

namespace LinearMap.FiniteProjective

end LinearMap.FiniteProjective

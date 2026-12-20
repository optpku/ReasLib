/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import ReasLib.LinearAlgebra.Trace.GroupAlgebra
public import ReasLib.RepresentationTheory.Coinvariants
public import ReasLib.RepresentationTheory.MonoidAlgebra.Restriction

/-!
# Coinvariants complexes and their degree-one endomorphisms
-/

@[expose] public section

open CategoryTheory HomologicalComplex
open scoped MonoidAlgebra

noncomputable section

universe u v w

namespace MonoidAlgebra.Coinvariants

variable {Λ : Type u} {G : Type v} {Γ : Type w}
variable [Ring Λ] [Group G] [Monoid Γ]

/-- A monoid-algebra differential restricted to coefficient scalars. -/
def restrictD (P : ChainComplex (ModuleCat.{u} (Λ[Γ])) ℕ)
    [∀ n, Module Λ (P.X n)] [∀ n, IsScalarTower Λ (Λ[Γ]) (P.X n)]
    (n : ℕ) : P.X (n + 1) →ₗ[Λ] P.X n :=
  (P.d (n + 1) n).hom.restrictScalars Λ

variable (S : NatMonoidExtension G Γ) (P : ChainComplex (ModuleCat.{u} (Λ[Γ])) ℕ)
variable [∀ n, Module (Λ[G]) (P.X n)] [∀ n, Module Λ (P.X n)]
variable [∀ n, IsScalarTower Λ (Λ[Γ]) (P.X n)]
variable [∀ n, IsScalarTower Λ (Λ[G]) (P.X n)]
variable [hRestriction : ∀ n, IsRestrictionAlongInl Λ S (P.X n)]

end MonoidAlgebra.Coinvariants

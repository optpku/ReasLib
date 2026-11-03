/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Ring.NegOnePow
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Trace
public import ReasLib.GroupTheory.MonoidExtension.Conjugacy
public import ReasLib.RepresentationTheory.Coinvariants.Complex
public import ReasLib.RepresentationTheory.MonoidAlgebra.Trivial
public import ReasLib.RepresentationTheory.Homological.CoinvariantsResolution
public import ReasLib.RepresentationTheory.Homological.GroupHomology.Finite

/-!
# Alternating traces of coinvariants resolutions

The degree-one generator acts on the coinvariants complex. Its alternating trace
is the trace of the induced endomorphism of the corresponding perfect derived object.
-/

@[expose] public section

open Ring CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped MonoidAlgebra Ring
open MonoidAlgebra

noncomputable section

universe u v w

namespace LinearMap.FiniteProjective

section Monoid

variable {Λ : Type u} {G : Type v} {Γ : Type w}
variable [Ring Λ] [Group G] [Monoid Γ] [hFiniteG : Finite G]
variable (S : NatMonoidExtension G Γ)
variable (P : ChainComplex (ModuleCat.{u} (Λ[Γ])) ℕ)
variable [∀ n, Module (Λ[G]) (P.X n)] [∀ n, Module Λ (P.X n)]
variable [∀ n, IsScalarTower Λ (Λ[Γ]) (P.X n)]
variable [∀ n, IsScalarTower Λ (Λ[G]) (P.X n)]
variable [∀ n, IsRestrictionAlongInl Λ S (P.X n)]
variable [hFinite : ∀ n, Module.Finite (Λ[G]) (P.X n)]
variable [hProjective : ∀ n, Module.Projective (Λ[G]) (P.X n)]

end Monoid

section GroupExtension

variable {Λ : Type u} {G : Type v} {E : Type w}
variable [Ring Λ] [Group G] [Group E] [Finite G]
variable (T : GroupExtension G E (Multiplicative ℤ))

end GroupExtension

section InvertibleOrder

variable {Λ G E : Type u} [CommRing Λ] [Group G] [Group E] [Finite G]
variable (T : GroupExtension G E (Multiplicative ℤ))

end InvertibleOrder

end LinearMap.FiniteProjective

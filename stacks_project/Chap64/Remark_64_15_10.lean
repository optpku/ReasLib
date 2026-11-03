/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.LinearAlgebra.Trace.CoinvariantsComplex

/-!
# The trivial trace formula for a finite group

A finite projective resolution of the trivial module computes group homology
and Tor after taking kernel-group coinvariants. The action of the degree-one
generator has the displayed centralizer trace formula on the associated perfect
derived object. This gives a point-count interpretation on `BG`; over a field
of characteristic prime to the group order the weighted count equals one.
The later trace formula (64.14.3.1) and Section 64.30 give further interpretations.
-/

open Ring CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped MonoidAlgebra Ring
open MonoidAlgebra

universe u v w

section Traces

variable {Λ : Type u} {G : Type v} {E : Type w}
variable [Ring Λ] [Group G] [Group E] [Finite G]
variable (T : GroupExtension G E (Multiplicative ℤ))

/- Remark 64.15.10
The degree-one generator acts on the perfect derived coinvariants object of the
bounded resolution. Its trace is the sum of inverse centralizer orders.
-/

end Traces

section DerivedCoinvariants

variable {Λ G Γ : Type u} [Ring Λ] [Group G] [Monoid Γ] [Finite G]
variable (S : NatMonoidExtension G Γ)
variable (P : ChainComplex (ModuleCat.{u} (Λ[Γ])) ℕ)
variable [∀ n, Module (Λ[G]) (P.X n)] [∀ n, Module Λ (P.X n)]
variable [∀ n, IsScalarTower Λ (Λ[Γ]) (P.X n)]
variable [∀ n, IsScalarTower Λ (Λ[G]) (P.X n)]
variable [∀ n, IsRestrictionAlongInl Λ S (P.X n)]
variable [∀ n, Module.Finite (Λ[G]) (P.X n)]
variable [∀ n, Module.Projective (Λ[G]) (P.X n)]

end DerivedCoinvariants

section Homology

variable {Λ G Γ : Type u} [CommRing Λ] [Group G] [Monoid Γ] [Finite G]
variable (S : NatMonoidExtension G Γ)
variable (P : ChainComplex (ModuleCat.{u} (Λ[Γ])) ℕ)
variable [∀ n, Module (Λ[G]) (P.X n)] [∀ n, Module Λ (P.X n)]
variable [∀ n, IsScalarTower Λ (Λ[Γ]) (P.X n)]
variable [∀ n, IsScalarTower Λ (Λ[G]) (P.X n)]
variable [∀ n, IsRestrictionAlongInl Λ S (P.X n)]
variable [∀ n, Module.Finite (Λ[G]) (P.X n)]
variable [∀ n, Module.Projective (Λ[G]) (P.X n)]

open Classical in
#check (groupHomologyIsoTor (Rep.trivial Λ G Λ) :
  ∀ n : ℕ, groupHomology (Rep.trivial Λ G Λ) n ≅
    ((Rep.Tor Λ G n).obj (Rep.trivial Λ G Λ)).obj (Rep.trivial Λ G Λ))

#check (groupHomology.H0IsoOfIsTrivial (Rep.trivial Λ G Λ) :
  groupHomology (Rep.trivial Λ G Λ) 0 ≅ ModuleCat.of Λ Λ)

#check (groupHomology.H0IsoOfIsTrivial_inv_eq_π (Rep.trivial Λ G Λ) :
  (groupHomology.H0IsoOfIsTrivial (Rep.trivial Λ G Λ)).inv =
    groupHomology.H0π (Rep.trivial Λ G Λ))

end Homology

section InvertibleOrder

variable {Λ G E : Type u} [CommRing Λ] [Group G] [Group E] [Finite G]
variable (T : GroupExtension G E (Multiplicative ℤ))

end InvertibleOrder

section Counting

variable {G : Type v} {E : Type w} [Group G] [Group E] [Finite G]
variable (T : GroupExtension G E (Multiplicative ℤ))

end Counting

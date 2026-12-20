/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Noetherian.Basic
public import ReasLib.RingTheory.Topology.Adic.Complete
public import ReasLib.RingTheory.Topology.Adic.Hom
public import ReasLib.RingTheory.AdicCompletion.TopologicallyFiniteType
public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent

/-!
# Rig-smooth algebras and continuous homomorphisms

An algebra over a Noetherian pair `(A, I)` is rig-smooth when it is
topologically of finite type and some power of `I` annihilates
`Ext¹_B(NL_{B/A}^∧, N)` for every `B`-module `N`. A continuous homomorphism of
adic Noetherian topological rings is rig-smooth when this holds for some,
equivalently any, ideal of definition of `A` that also induces the ambient
topology on `B`.
-/

@[expose] public section

universe u

namespace Algebra

variable {A : Type u} [CommRing A]

/-- Some power `I ^ c` annihilates `Ext¹_B(NL_{B/A}^∧, N)` for every
`B`-module `N`, computed from a finite completed presentation as the cokernel
of `Hom(⊕ᵢ B dx_i, N) → Hom(J / J², N)`. -/
def annihilatesExt1NaiveCotangent (I : Ideal A) (B : Type u) [CommRing B]
    [Algebra A B] (c : ℕ) : Prop :=
  ∃ (ι : Type u) (_ : Fintype ι) (P : NaiveCotangent.Adic.Presentation A B I ι),
    ∀ (N : Type u) [AddCommGroup N] [Module B N],
      ∀ a ∈ I ^ c,
        ∀ f : P.toExtension.Cotangent →ₗ[B] N,
          ∃ k : (ι → B) →ₗ[B] N,
            ∀ x : P.toExtension.Cotangent,
              (algebraMap A B a) • f x = k (NaiveCotangent.Adic.jacobian P x)

/-- An `A`-algebra `B` is rig-smooth over the pair `(A, I)` when it is
topologically of finite type and some power of `I` annihilates
`Ext¹_B(NL_{B/A}^∧, N)` for every `B`-module `N`. -/
class RigSmooth (I : Ideal A) (B : Type u) [CommRing B] [Algebra A B] : Prop
    extends TopologicallyFiniteType I B where
  /-- Some power of `I` annihilates `Ext¹` of the completed naive cotangent
  complex. -/
  exists_pow_annihilates_ext1 : ∃ c : ℕ, annihilatesExt1NaiveCotangent I B c

namespace RigSmooth

end RigSmooth

end Algebra

namespace RingHom

variable {A B : Type u} [CommRing A] [CommRing B]
variable [TopologicalSpace A] [TopologicalSpace B]
variable [TopologicalRing.IsAdicRing A] [TopologicalRing.IsAdicRing B]
variable [IsNoetherianRing A] [IsNoetherianRing B]

/-- A continuous homomorphism of adic Noetherian topological rings is rig-smooth
when `B` is rig-smooth over `(A, I)` for some ideal of definition `I` of `A`
that induces the ambient topology on `B`. -/
class RigSmooth (φ : A →+* B) : Prop extends Continuous φ where
  /-- There is an ideal of definition of `A` inducing the topology on `B` and
  making `B` rig-smooth over `(A, I)` via `φ`. -/
  exists_idealOfDefinition :
    ∃ I : Ideal A,
      TopologicalRing.Ideal.IsIdealOfDefinition I ∧
        IsAdic (Ideal.map φ I) ∧
          @Algebra.RigSmooth A _ I B _ φ.toAlgebra

namespace RigSmooth

end RigSmooth

end RingHom

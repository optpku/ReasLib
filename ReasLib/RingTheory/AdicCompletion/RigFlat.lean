/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import ReasLib.RingTheory.AdicCompletion.LocalizationAway
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import ReasLib.RingTheory.AdicCompletion.TopologicallyFiniteType
public import ReasLib.RingTheory.Topology.Adic.Complete
public import ReasLib.RingTheory.Topology.Adic.Continuity
public import ReasLib.RingTheory.Topology.Adic.Hom

/-!
# Rig-flat homomorphisms of adic Noetherian rings

A continuous homomorphism of adic Noetherian topological rings is naively
rig-flat when it is adic, topologically of finite type, and localizations of
the target at topologically nilpotent elements of the source remain flat. It is
rig-flat when every induced map of completed principal localizations is naively
rig-flat.
-/

@[expose] public section

universe u

namespace RingHom

variable {A B : Type u} [CommRing A] [CommRing B]
variable [TopologicalSpace A] [TopologicalRing.IsAdicRing A]

/-- A homomorphism is topologically of finite type when some ideal of definition
of the source makes the target topologically of finite type as an algebra over
that pair. -/
def TopologicallyFiniteType (φ : A →+* B) : Prop :=
  ∃ I : Ideal A,
    TopologicalRing.Ideal.IsIdealOfDefinition I ∧
      @Algebra.TopologicallyFiniteType A _ I B _ φ.toAlgebra

namespace TopologicallyFiniteType

end TopologicallyFiniteType

end RingHom

namespace Algebra

variable {A : Type u} [CommRing A]

/-- An algebra over the pair `(A, I)` is naively rig-flat when it is
topologically of finite type and localizations of the target away from elements
with a power in `I` remain `A`-flat. -/
class NaiveRigFlat (I : Ideal A) (B : Type u) [CommRing B] [Algebra A B] : Prop
    extends TopologicallyFiniteType I B where
  /-- Localizing the target away from an element with a power in `I` preserves
  `A`-flatness. -/
  flat_of_pow_mem :
    ∀ a : A, (∃ n : ℕ, a ^ n ∈ I) → Module.Flat A (Localization.Away (algebraMap A B a))

namespace NaiveRigFlat

end NaiveRigFlat

end Algebra

namespace RingHom

variable {A B : Type u} [CommRing A] [CommRing B]
variable [TopologicalSpace A] [TopologicalSpace B]
variable [TopologicalRing.IsAdicRing A] [TopologicalRing.IsAdicRing B]
variable [IsNoetherianRing A] [IsNoetherianRing B]

namespace NaiveRigFlat

end NaiveRigFlat

end RingHom

namespace RingHom

variable {A B : Type u} [CommRing A] [CommRing B]
variable [TopologicalSpace A] [TopologicalSpace B]
variable [TopologicalRing.IsAdicRing A] [TopologicalRing.IsAdicRing B]
variable [IsNoetherianRing A] [IsNoetherianRing B]

namespace RigFlat

end RigFlat

end RingHom

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.AdicCompletion.RigEtale
public import ReasLib.RingTheory.Topology.FiniteType

/-!
# Rig-étaleness and ideals of definition

For continuous homomorphisms of adic Noetherian rings, rig-étaleness is
independent of the choice of ideal of definition of the source.
-/

@[expose] public section

universe u

open TopologicalRing
open TopologicalRing.Ideal

namespace RingHom

variable {A B : Type u} [CommRing A] [CommRing B]

/-- The target of a ring homomorphism is rig-étale over `(A, I)` when it is
rig-étale for the algebra structure induced by that homomorphism. -/
def IsRigEtaleOver (φ : A →+* B) (I : Ideal A) : Prop :=
  @Algebra.RigEtale A _ I B _ φ.toAlgebra

/-- Rig-étaleness along a ring homomorphism agrees with algebraic rig-étaleness
for its induced algebra structure. -/
theorem isRigEtaleOver_iff (φ : A →+* B) (I : Ideal A) :
    φ.IsRigEtaleOver I ↔ @Algebra.RigEtale A _ I B _ φ.toAlgebra :=
  Iff.rfl

variable [TopologicalSpace A] [IsAdicRing A] [IsNoetherianRing A]
variable [TopologicalSpace B] [IsAdicRing B] [IsNoetherianRing B]

end RingHom

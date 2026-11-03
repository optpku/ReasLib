/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.EssentialFiniteness.Basic
public import ReasLib.RingTheory.Flatness.LocalCriterion.ClosedFiber.Noetherian

/-!
# The Finitely Presented Closed-Fiber Flatness Criterion

@stack 00R7

This is the approximation-stable form of the closed-fiber criterion.  As in
the Noetherian leaf, a single top-ring module is primitive data and all lower
actions are canonical `RestrictScalars` views.  The two essentially finite
presentation hypotheses remain explicit because they are evidence about the
chosen maps, rather than coherent ambient instances.
-/

@[expose] public section

open IsLocalRing
open scoped TensorProduct Algebra.TensorProduct.Right

universe u v w x

section

variable {R : Type u} {S : Type v} {S' : Type w} {M : Type x}
variable [CommRing R] [CommRing S] [CommRing S']
variable [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
variable [IsLocalRing R] [IsLocalRing S] [IsLocalRing S']
variable [IsLocalHom (algebraMap R S)] [IsLocalHom (algebraMap S S')]
variable [AddCommGroup M] [Module S' M] [Module.FinitePresentation S' M]

namespace Module.Flat.ClosedFiber

end Module.Flat.ClosedFiber

namespace RingHom.Flat.ClosedFiber

end RingHom.Flat.ClosedFiber

end

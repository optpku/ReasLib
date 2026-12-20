/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.Topology.Algebra.Ring.Ideal
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Topological Formal Smoothness

@stack 07EB
@stack 07EF
-/

open scoped Topology

universe u v

namespace RingHom

section

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S]

end

section

variable {R : Type u} {S : Type v}
variable [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]

/-- Definition 15.37.1: a continuous ring homomorphism is topologically formally smooth when
every square-zero lifting problem with discrete quotient admits a continuous lift. -/
@[stacks 07EB "topological formal smoothness"]
class FormallySmoothTopologically (f : R →+* S) : Prop extends Continuous f where
  /-- Continuous square-zero lifting for the given ring homomorphism. -/
  lift_condition {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
      [DiscreteTopology A]
      (J : Ideal A) [DiscreteTopology (A ⧸ J)] (hJ : J ^ 2 = ⊥)
      (g : S →+* A ⧸ J) (hg : Continuous g)
      (g0 : R →+* A) (hg0 : Continuous g0)
      (comm : (Ideal.Quotient.mk J).comp g0 = g.comp f) :
      ∃ gLift : S →+* A, Continuous gLift ∧
        (Ideal.Quotient.mk J).comp gLift = g ∧ gLift.comp f = g0

section

omit [TopologicalSpace S] [IsTopologicalRing S]

end

end

end RingHom

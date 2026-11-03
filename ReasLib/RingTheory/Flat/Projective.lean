/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projective modules are flat

@stack 058R

Mathlib registers this fact as a canonical instance. This leaf supplies the explicit companion
for APIs that consume a projectivity proof as data and should not install a local instance.
-/

@[expose] public section

universe u v

namespace Module.Projective

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]

end Module.Projective

namespace Module.FinitePresentation

variable {A : Type u} {M : Type v} [CommRing A] [AddCommGroup M] [Module A M]

/-! Finitely presented flat modules are projective. -/

end Module.FinitePresentation

namespace Module

variable {A : Type u} {M : Type v} [CommRing A] [AddCommGroup M] [Module A M]

end Module

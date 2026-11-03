/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.Determinant.Projective
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.RingTheory.Flat.EquationalCriterion

@[expose] public section

noncomputable section

universe u v

namespace LinearMap.FiniteProjective

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

end LinearMap.FiniteProjective

namespace Algebra.FiniteProjective

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Finite R S] [Module.Projective R S]

end Algebra.FiniteProjective

namespace Module

end Module

end

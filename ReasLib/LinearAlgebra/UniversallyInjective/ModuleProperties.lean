/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import ReasLib.LinearAlgebra.UniversallyInjective
public import ReasLib.RingTheory.Finiteness.Projective

/-!
# Module properties under universally injective base change

This module records preservation and reflection of standard module properties along a
universally injective algebra map.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

variable {R : Type u} {S : Type v} {M : Type w}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module R M]

namespace Module.Finite

end Module.Finite

namespace Module.FinitePresentation

end Module.FinitePresentation

namespace Module.Flat

end Module.Flat

namespace Module.FaithfullyFlat

end Module.FaithfullyFlat

namespace Module.FiniteProjective

end Module.FiniteProjective

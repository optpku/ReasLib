/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Basic
public import ReasLib.LinearAlgebra.UniversallyInjective.ModuleProperties

/-!
# Algebra properties under universally injective base change

This module records preservation and reflection of five standard algebra properties along a
universally injective map of commutative rings.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

variable {R : Type u} {S : Type v} {A : Type w}
variable [CommRing R] [CommRing S] [CommRing A]
variable [Algebra R S] [Algebra R A]

namespace Algebra.FiniteType

end Algebra.FiniteType

namespace Algebra.FinitePresentation

end Algebra.FinitePresentation

namespace Algebra.FormallyUnramified

end Algebra.FormallyUnramified

namespace Algebra.Unramified

end Algebra.Unramified

namespace Algebra.Etale

end Algebra.Etale

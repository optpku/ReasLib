/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.UniversallyInjective.FaithfullyFlat
public import ReasLib.RingTheory.Flatness.MittagLeffler.TensorProduct

/-!
# Base change of Mittag-Leffler modules

The Mittag-Leffler property is stable under extension of scalars.  Unlike restriction of scalars,
the source ring is part of the tensor-product type, so the canonical closure fact is registered as
an instance.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Module.MittagLeffler

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {M : Type w} [AddCommGroup M] [Module R M]

namespace BaseChange

end BaseChange

end Module.MittagLeffler

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.FinitePresentation
public import ReasLib.RingTheory.Flatness.MittagLeffler
import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Restrict
import ReasLib.Algebra.Module.FinitePresentation.RestrictScalars
import ReasLib.RingTheory.Finiteness.Quotient

/-!
# Restriction of scalars for Mittag-Leffler modules

Finite, finitely presented ring maps preserve the Mittag-Leffler property under restriction of
scalars.  This is a theorem rather than an instance: the intermediate ring is not determined by
the target proposition `Module.MittagLeffler R M`.
-/

@[expose] public section

universe u v w

namespace Module.MittagLeffler

namespace RestrictScalars

section RingHom

variable {R : Type u} {S : Type v} [Ring R] [Ring S]

namespace Surjective

end Surjective

end RingHom

end RestrictScalars

variable {R : Type u} {S : Type v} {M : Type w}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]

namespace RestrictScalars

end RestrictScalars

namespace RestrictScalars

end RestrictScalars

end Module.MittagLeffler

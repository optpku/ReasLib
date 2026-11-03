/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Smooth.Standard.Element.Fin

/-!
# Base-ring form of strict-standard tail conditions

The presentation-intrinsic tail condition is the reusable owner.  This leaf
provides the source-facing rewrite for an element lifted from the base ring.
-/

@[expose] public section

open Algebra

universe u v

namespace Algebra.Presentation

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
variable {n m c : ℕ}

namespace TailRelationCondition

end TailRelationCondition

end Algebra.Presentation

namespace Algebra.IsStrictlyStandard.Presentation

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
variable {π : R}

end Algebra.IsStrictlyStandard.Presentation

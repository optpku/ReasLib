/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.RingHom.Smooth
public import ReasLib.RingTheory.Smooth.AtPrime.Locality
public import ReasLib.RingTheory.Smooth.SingularLocus

@[expose] public section

/-!
# Singular ideals and localization

The singular ideal detects the principal localizations on which an algebra
is smooth.  These statements use the Stacks-style `SmoothAtPrime`, so no
finite-presentation assumption is needed.

@stack 07C5
-/

universe u v

namespace Algebra

variable {R : Type u} {A : Type v}
variable [CommRing R] [CommRing A] [Algebra R A]

namespace SingularIdeal

end SingularIdeal

end Algebra

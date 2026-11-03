/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Depth.Exact
public import Mathlib.RingTheory.KrullDimension.Regular

import ReasLib.RingTheory.Depth.IdealExact
import Mathlib.RingTheory.Regular.Category

/-!
# Depth and Regular Sequences

This leaf records the one-step depth formula and the existence of maximal
regular-sequence extensions.  Maximal-ideal containment is separated as a
general local-ring lemma with no finiteness or Noetherian assumptions.
-/

@[expose] public section

open RingTheory.Sequence IsLocalRing
open scoped ENat

universe u v

namespace RingTheory.Sequence

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

namespace IsSMulRegular

end IsSMulRegular

namespace IsRegular

end IsRegular

end RingTheory.Sequence

namespace RingTheory.Sequence.IsRegular

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

end RingTheory.Sequence.IsRegular

namespace Module

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module

namespace Ideal

variable {R : Type u} [CommRing R]

end Ideal

namespace Ideal

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable {M : Type v} [AddCommGroup M] [Module A M] [Module.Finite A M]

end Ideal

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.AssociatedGraded.DegreeZero
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Module

/-!
# Degree-Zero Scalars on an Associated Graded Module

The equivalence `(R ⧸ I) ≃ (gr_I(R))₀` canonically restricts the scalar
action on `gr_I(M)`.  This file owns that instance once, so downstream Hilbert
function arguments do not rebuild local `Module`, `SMul`, or scalar-tower
instances.
-/

@[expose] public section

noncomputable section

universe u v

namespace Ideal.AssociatedGraded

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Ideal.AssociatedGraded

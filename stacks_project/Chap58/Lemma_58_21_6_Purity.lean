/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.Purity

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

/- Compatibility check for the local purity predicate. -/
#check (AlgebraicGeometry.PuncturedSpectrum.HasPurity :
  ∀ (A : Type u) [CommRing A] [IsLocalRing A], Prop)

/- Compatibility check for the local purity extension criterion. -/

end AlgebraicGeometry.PuncturedSpectrum

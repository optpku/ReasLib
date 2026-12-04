/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.RingTheory.Localization.Specializing

/-!
# Specializing localizations and closed immersions

This module re-exports the localization of a ring `A` at elements that become
units in `(A ⧸ I)_f`, the coordinate ring of the affine stratum
`D(f) ∩ V(I)`. It also re-exports the theory of closed immersions of schemes,
which are closed embeddings on points with surjective maps on stalks.
-/

@[expose] public section

open AlgebraicGeometry Localization

universe u

namespace Localization.Specializing

variable {A : Type u} [CommRing A]

end Localization.Specializing

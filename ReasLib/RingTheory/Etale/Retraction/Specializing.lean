/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Etale.Retraction
public import ReasLib.RingTheory.Localization.Specializing

/-!
# Étale retractions and specializing localizations

This module re-exports the property that every faithfully flat étale algebra
over a ring admits an algebra retraction. It also re-exports the construction
associated to a locally closed stratum `D(f) ∩ V(I)` of the prime spectrum of
`A`, obtained by inverting the elements of `A` that are units in `(A ⧸ I)_f`.
-/

@[expose] public section

universe u

namespace Algebra.HasFaithfullyFlatEtaleRetraction

end Algebra.HasFaithfullyFlatEtaleRetraction

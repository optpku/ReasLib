/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.EqualDifferential
import StacksCheckRecall

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

universe u v

namespace CategoryTheory.TwoPeriodicEndomorphism

variable {R : Type u} [CommRing R] [IsLocalRing R]

/- Lemma 42.68.16 (1): an exact finite-length two-periodic endomorphism complex
with equal differentials has length twice the length of their common range. -/

/- Lemma 42.68.16 (2): the determinant of an exact finite-length two-periodic
endomorphism complex with equal differentials is the parity sign of their common range. -/

/- Lemma 42.68.16 (3): the determinant of an exact finite-length two-periodic
endomorphism complex with equal differentials is the parity sign of half its length. -/

end CategoryTheory.TwoPeriodicEndomorphism

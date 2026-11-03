/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.FinitePointSequenceSupport

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.PointBlowupSequence

/- Every center in a finite point-blowup sequence lies over the specified subset of its
initial scheme. -/

/- An empty point-blowup sequence has no centers. -/

/- Center support for a nonempty point-blowup sequence consists of support for its first
center and support for the remaining centers after pulling back the specified subset. -/

/- Center support for a concatenated point-blowup sequence is equivalent to support for the
first sequence and support for the second sequence over the inverse image of the original
subset. -/

end AlgebraicGeometry.Scheme.PointBlowupSequence

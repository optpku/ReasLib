/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Determinant
import StacksCheckRecall

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v

namespace CategoryTheory.TwoPeriodicEndomorphism

variable {R : Type u} [CommRing R] [IsLocalRing R]

/- Remark 42.68.14: for nonzero determinant symbols of the two differential ranges,
the two short-exact concatenations differ by the signed determinant of the exact
finite-length two-periodic complex. -/

end CategoryTheory.TwoPeriodicEndomorphism

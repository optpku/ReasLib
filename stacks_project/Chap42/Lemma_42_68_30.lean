/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.ScalarQuotient.Determinant.Multiplicativity
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.ScalarQuotient.Determinant.Swap
import StacksCheckRecall

@[expose] public section

universe u v

namespace CategoryTheory.TwoPeriodicEndomorphism

/- Lemma 42.68.30 (1): for regular scalars `a`, `b`, and `c` on a finite
dimension-one module `M`, one has `d_M(a, b * c) = d_M(a, b) * d_M(a, c)`. -/

/- Lemma 42.68.30 (2): for regular scalars `a` and `b` on a finite
dimension-one module `M`, one has `d_M(a, b) * d_M(b, a) = 1`. -/

end CategoryTheory.TwoPeriodicEndomorphism

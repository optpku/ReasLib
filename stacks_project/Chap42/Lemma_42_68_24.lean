/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.ThreeEndomorphisms.Determinant

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace CategoryTheory.TwoPeriodicEndomorphism

/- Lemma 42.68.24 (1): the complex on `M` with differentials `alpha` and
`beta.comp gamma` is exact. -/

/- Lemma 42.68.24 (2): the complex on `range gamma` with the restrictions of
`alpha` and `beta` is exact. -/

/- Lemma 42.68.24 (3): the complex on `M ⧸ ker beta` with the endomorphisms induced
by `alpha` and `gamma` is exact. -/

/- Lemma 42.68.24 (4): the periodic determinant on `M` factors as the determinant on
`range gamma` followed by the determinant on `M ⧸ ker beta`. -/

end CategoryTheory.TwoPeriodicEndomorphism

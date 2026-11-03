/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Spec.FractionRing.DimensionOne

@[expose] public section

open AlgebraicGeometry

universe u

namespace FractionRing.SubringPair

variable {K : Type u} [Field K]

variable (P : FractionRing.SubringPair K)
variable [IsNoetherianRing P.left] [Finite (MaximalSpectrum P.left)]
variable [IsNoetherianRing P.right] [Finite (MaximalSpectrum P.right)]

/- Lemma 33.37.6 (1): if both components of a fraction-subring pair are
Noetherian semilocal domains of dimension one and the tensor comparison is
surjective, the two affine spectrum maps are open immersions whose ranges
cover the intersection spectrum. -/

/- The same hypotheses yield two localization-away charts
whose defining elements generate the unit ideal in the intersection. -/

/- Lemma 33.37.6 (2): under the same hypotheses, surjectivity of the tensor
comparison upgrades to bijectivity. -/

end FractionRing.SubringPair

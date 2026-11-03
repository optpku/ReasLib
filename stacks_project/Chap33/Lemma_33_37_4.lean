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
variable [IsDiscreteValuationRing P.right]

/- Lemma 33.37.4 (1): if some unit of the left component is outside the
intersection, the two affine spectrum maps are open immersions whose open
ranges cover the spectrum of the intersection. -/

/- Lemma 33.37.4 (2): if some unit of the left component is outside the
intersection, the canonical tensor comparison to the ambient field is
bijective. -/

/- Lemma 33.37.4 (3): if every unit of the left component belongs to the
intersection, the right valuation subring dominates the localization of the
left component at some maximal ideal. -/

/- Lemma 33.37.4 (4): if every unit of the left component belongs to the
intersection, the canonical tensor comparison to the ambient field is not
surjective. -/

/- The first case admits localization-away presentations whose defining
elements generate the unit ideal in the intersection. -/

end FractionRing.SubringPair

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.LocalizedChern.ClosedCover.WhitneySum

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

open ChernClass.Derived
open RingedSpace.ModuleDerived
open BivariantClass.Cutoff
open ChowCohomology.Nonnegative.Completion

/- Lemma 42.47.8: the cutoff total Chern series of a biproduct is the
sum-cutoff product of the two cutoff total Chern series, with ambient coefficients
below the cutoff and the localized extensions of Lemma 42.47.1 at and above it.

Source correction (0FAL): hypothesis (2) requires the restrictions to `X₁`,
not merely to `X₁ ∩ X₂`, to be degree-zero finite locally free modules of ranks
strictly less than `p` and `q`. The product includes every nonnegative coefficient,
using proper pushforward of relative inputs below the output cutoff. -/

end AlgebraicGeometry.LocalizedChern

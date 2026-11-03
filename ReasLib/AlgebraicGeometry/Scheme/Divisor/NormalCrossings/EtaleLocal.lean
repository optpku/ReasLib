/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.NormalCrossings
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Noetherian

/-!
# Étale-local normal crossings divisors

This module defines normal crossings divisors by strict normal crossings on pointed étale
neighbourhoods of their support points.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry

namespace IsNormalCrossingsDivisor

end IsNormalCrossingsDivisor

namespace IsStrictNormalCrossingsDivisor

end IsStrictNormalCrossingsDivisor

end AlgebraicGeometry

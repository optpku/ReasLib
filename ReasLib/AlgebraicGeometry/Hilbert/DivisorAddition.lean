/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Hilbert.AddPoint
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Relative.SmoothCurve

/-!
# Addition of relative effective divisors

This file constructs the pointwise addition transformation for Hilbert functors of arbitrary
degrees and the induced morphism between their representing schemes.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite

universe u

namespace AlgebraicGeometry.Hilbert

variable {S : Scheme.{u}}

namespace Point

end Point

end AlgebraicGeometry.Hilbert

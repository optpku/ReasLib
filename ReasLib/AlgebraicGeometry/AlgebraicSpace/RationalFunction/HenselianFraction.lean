/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalFunction.ChartPullback
public import ReasLib.AlgebraicGeometry.Scheme.RationalFunction.AffineFraction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian.EtaleChart
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Integral
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Decent
public import ReasLib.RingTheory.Localization.TotalQuotient

/-! # Rational functions in henselian total quotient rings -/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

variable {X : AlgebraicSpace S} [IsLocallyNoetherian X] 

end AlgebraicGeometry.AlgebraicSpace

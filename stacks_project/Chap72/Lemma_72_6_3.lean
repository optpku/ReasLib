/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.HenselianLocalRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalFunction.Sections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalFunction.Pullback
import StacksCheckRecall

/-!
# Henselian local rings at generic points of prime divisors

On a locally Noetherian integral algebraic space, the henselian local ring at the
generic point of a prime divisor is a reduced 1-dimensional Noetherian local ring,
and the function field embeds canonically into its total ring of fractions.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable [h_locallyNoetherian : IsLocallyNoetherian X] 

/- Lemma 72.6.3 -/

end AlgebraicGeometry.AlgebraicSpace

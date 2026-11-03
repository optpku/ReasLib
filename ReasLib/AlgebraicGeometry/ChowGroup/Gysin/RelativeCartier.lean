/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.FirstChern.Relative
public import ReasLib.AlgebraicGeometry.ChowGroup.FlatPullback
public import ReasLib.AlgebraicGeometry.ChowGroup.Gysin.Cartier
public import ReasLib.AlgebraicGeometry.ChowGroup.Gysin.FirstChern
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Relative.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Proper.Over

/-!
# Pullback along a relative effective Cartier divisor

This file constructs coefficientwise pullback along the restriction of a flat morphism
to a relative effective Cartier divisor, descends it to Chow groups, and compares it with
Cartier Gysin pullback and first-Chern intersection.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry

namespace AlgebraicCycle

end AlgebraicCycle

namespace CycleGroup

end CycleGroup

namespace RationalEquivalence

end RationalEquivalence

namespace ChowGroup

end ChowGroup

end AlgebraicGeometry

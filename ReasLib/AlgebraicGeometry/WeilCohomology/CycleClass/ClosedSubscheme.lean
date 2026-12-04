/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil
public import ReasLib.AlgebraicGeometry.ChowCohomology.Blowup
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.AssociatedSheaf

/-!
# Ingredients for cycle classes of closed subschemes

This module brings together the pre-Weil cohomology setting, Chow theory of
blowups, Picard groups, and the invertible sheaves associated to effective
Cartier divisors.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u v w x y z

namespace WeilCohomology

namespace CycleClass

end CycleClass
end WeilCohomology

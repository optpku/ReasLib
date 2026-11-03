/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Connection
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Epi
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.DividedPower.DeRham
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.FormComparison

/-!
# Exterior calculus for divided-power relative differentials

Ordinary relative exterior differentials descend through the divided-power relation
quotients. The normalized degree-one differential is the canonical divided-power
differential into the second exterior-power sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry RelativeDerivation

noncomputable section

universe u

namespace DividedPowerScheme.RelativeDifferentials

variable (T : DividedPowerScheme.{u}) (S : Scheme.{u}) (f : T.scheme ⟶ S)

end DividedPowerScheme.RelativeDifferentials

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Action
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower.Comparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Successive quotients of powers of an invertible ideal sheaf

An invertible ideal subsheaf has integral tensor powers.  Multiplication by the ideal gives the
successor inclusions, and their cokernels form canonical short exact rows relating two successive
graded pieces.  This file owns that algebraic input independently of eta complexes, derived
categories, and Bockstein operators.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite.IdealSheaf

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.IdealSheaf.Power

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.IdealSheaf.Power

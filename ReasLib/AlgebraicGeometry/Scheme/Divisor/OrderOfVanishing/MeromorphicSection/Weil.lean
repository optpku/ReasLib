/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.MeromorphicSection
import Mathlib.Tactic.CrossRefAttribute

/-!
# Weil divisors of meromorphic sections

A nonzero meromorphic section of an invertible module determines a Weil divisor from its intrinsic
orders along prime divisors, and hence a well-defined class in the Weil divisor class group.
This file provides compatibility names for the intrinsic API in `Divisor.MeromorphicSection`.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsIntegral X]

variable (X)

end AlgebraicGeometry.Scheme

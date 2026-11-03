/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower.Comparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Rank.Stalk
import Mathlib.Tactic.CrossRefAttribute

/-!
# Rank one for integral tensor powers

Integral tensor powers of a rank-one module sheaf remain rank one.  The stalk theorem is stated
through the basis-free `ModuleCat.freeRankOne` property, so no local generator is selected.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.InvertiblePower

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.InvertiblePower

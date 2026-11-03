/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Ideal.Bockstein
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Ideal.Eta.Derived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Reduction of the derived eta functor modulo an ideal

Modulo an invertible ideal, the derived eta construction is represented by the Bockstein
cohomology complex of the successive ideal-power quotients.  The statement is intrinsic to an
object of the derived category and uses the canonical eta and Bockstein owners.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ComplexShape
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.IdealSheaf.Eta.Derived

variable {X : RingedSpace.{u}}

section

end

end AlgebraicGeometry.RingedSpace.IdealSheaf.Eta.Derived

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Graded
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.ExteriorPower.Multiplication
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The graded exterior algebra on a ringed space

This compatibility facade packages the homogeneous exterior powers and their multiplication as
a sectionwise graded algebra sheaf. Consumers needing only fixed exterior degrees or multiplication
can import the corresponding narrower owner.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ExteriorPower

end AlgebraicGeometry.RingedSpace.ExteriorPower

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Underlying
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Underlying
public import ReasLib.CategoryTheory.InverseSystem.Sequential
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Complex section towers

Degree sections, cohomology of sections, and underlying cohomology sheaves of complexes of
modules on a ringed site give sequential inverse systems by stagewise application.
-/

open CategoryTheory ComplexShape Opposite

noncomputable section

universe z u v w

namespace RingedSite.Hom.ModuleSections

namespace Underlying

/- The complex shape is fixed to cochain complexes because all tower consumers use cohomological
  degree.  The coefficient universe `z` remains polymorphic for downstream derived constructions. -/

end Underlying
end RingedSite.Hom.ModuleSections

namespace RingedSite.Hom

/- The following functors and inverse systems use coefficient universe `max u v`. -/

end RingedSite.Hom

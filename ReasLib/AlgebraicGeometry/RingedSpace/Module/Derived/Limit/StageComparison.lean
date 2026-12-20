/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.Limit
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Compatibility
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stalkwise stage comparisons for derived limits

The canonical map to a stage is built from an explicit homotopy-limit presentation.  A companion
accepts the legacy `IsDerivedLimit` witness through its canonical presentation, so callers never
need to expose a product object, an inclusion into it, or a local product instance.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Limit

variable {X : RingedSpace.{u}}

/-- The map on degree-`m` cohomology sheaves induced by the projection from a presented
homotopy limit to stage `n`. -/
@[stacks 0D61 "cohomology-sheaf map to a stage of a derived limit"]
noncomputable def cohomologyStageMap
    {Ksys : SequentialInverseSystem (ModuleDerived X)} {K : ModuleDerived X}
    (P : HomotopyLimit.Presentation Ksys K) (m : ℤ) (n : ℕ) :
    (DerivedCategory.homologyFunctor X.Modules m).obj K ⟶
      (DerivedCategory.homologyFunctor X.Modules m).obj (Ksys.obj (op n)) :=
  (DerivedCategory.homologyFunctor X.Modules m).map (P.stageProjection n)

end AlgebraicGeometry.RingedSpace.ModuleDerived.Limit

end

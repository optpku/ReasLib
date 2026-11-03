/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.FormComparison
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.TraceRule
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.DegreeZero

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ComplexShape TopologicalSpace
open CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDifferentials

namespace TraceRule

/-- The absolute square regarded as a square of underlying ringed spaces. -/
abbrev absoluteRingedSquare {X Y : Scheme.{u}} (f : Y ⟶ X) :=
  (absoluteSquare f).map
    (Scheme.forgetToLocallyRingedSpace ⋙ LocallyRingedSpace.forgetToSheafedSpace)

end TraceRule

namespace IsTraceRule

end IsTraceRule

namespace TraceRule

end TraceRule

namespace IsTraceRule

end IsTraceRule

namespace TraceRule

end TraceRule

namespace IsTraceRule

end IsTraceRule

namespace TraceRule

/-- The relative square regarded as a square of underlying ringed spaces. -/
abbrev relativeRingedSquare {S X Y : Scheme.{u}}
    {f : Y ⟶ X} {a : Y ⟶ S} {b : X ⟶ S} (sq : CommSq f a b (𝟙 S)) :=
  sq.map (Scheme.forgetToLocallyRingedSpace ⋙ LocallyRingedSpace.forgetToSheafedSpace)

end TraceRule

namespace IsTraceRule

end IsTraceRule

namespace TraceRule

end TraceRule

end AlgebraicGeometry.Scheme.RelativeDifferentials

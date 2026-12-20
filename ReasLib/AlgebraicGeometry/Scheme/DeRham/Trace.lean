/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.FormComparison
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.DeterminantComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Determinant.CanonicalPullback
public import ReasLib.LinearAlgebra.Determinant.Projective
public import Mathlib.RingTheory.Trace.Defs
public import ReasLib.Algebra.Module.RelativeDualizing.BaseChange
public import ReasLib.Algebra.Module.RelativeDualizing.Product
public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.Cover
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.RegularSection
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Operations
public import ReasLib.CategoryTheory.Monoidal.Adjunction.ProjectionFormula

/-!
# Ringed-space squares for the de Rham trace

The trace comparison for differential forms uses commutative squares of
underlying ringed spaces. The abbreviation `absoluteRingedSquare` takes the
square of a scheme morphism over the terminal scheme to ringed spaces, and
`relativeRingedSquare` does the same for a square over a fixed base scheme.
The imports bring in the trace rule interface and exterior multiplication.
-/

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

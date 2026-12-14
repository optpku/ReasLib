/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Differentials.DeterminantComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.Tate
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.RegularSection.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.Trace
public import ReasLib.CategoryTheory.Monoidal.Adjunction.ProjectionFormula

/-!
# Trace and comparison for relative differentials

This module collects the canonical comparison imports for relative differentials,
the trace theory for syntomic morphisms, and the projection formula for monoidal
adjunctions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDifferentials

namespace TraceRule

end TraceRule

namespace IsTraceRule

end IsTraceRule

end AlgebraicGeometry.Scheme.RelativeDifferentials

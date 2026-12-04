/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Relative
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Trace

/-!
# Relative Frobenius and de Rham trace imports

This module brings together relative Frobenius in positive characteristic, the imports
for its behavior under smoothness, and the trace formalism for differential forms.
It also re-exports the absolute and relative squares viewed on underlying ringed spaces.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDifferentials

namespace TraceRule

end TraceRule

end AlgebraicGeometry.Scheme.RelativeDifferentials

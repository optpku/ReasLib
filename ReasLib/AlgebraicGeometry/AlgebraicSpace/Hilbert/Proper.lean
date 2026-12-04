/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Hilbert
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Ample.Relative
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints.Proper

/-!
# Hilbert and Quot prerequisites for proper algebraic spaces

This module re-exports the Hilbert and Quot infrastructure for tensoring
quotients and studying cohomology on fibers over fields. It also re-exports
relative ampleness for algebraic spaces and the framework for relative functors
of points represented by proper morphisms.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hilbert

end AlgebraicGeometry.AlgebraicSpace.Hilbert

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import ReasLib.AlgebraicGeometry.RelativeCycle
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers.Effective
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberCycleFamily.Operations

/-!
# Effective relative cycles and base change

This module re-exports the relative cycle, effectiveness, and fibre cycle family
operations modules. Relative cycles encode compatibility with specialization over
discrete valuation rings, and effectiveness requires nonnegative coefficients on
each fibre. The imported operations include base change and flat pullback of
families of fibre cycles.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

open Scheme.Hom

end AlgebraicGeometry

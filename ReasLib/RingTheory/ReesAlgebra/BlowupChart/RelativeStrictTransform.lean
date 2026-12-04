/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Flat.Fiber.GeometricallyIntegral
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.StrictTransform

/-!
# Relative strict transforms on affine blowup charts

This module re-exports the machinery for geometrically integral fibers and the
imports for strict transforms on affine blowup charts. The chart-side tools
include localization, primary components of modules, and module quotients.
-/

@[expose] public section

open AlgebraicGeometry CommRingCat
open Algebra.TensorProduct
open scoped AffineBlowupChart PrimeSpectrum TensorProduct

noncomputable section

universe u v

namespace AffineBlowupChart

namespace RelativeStrictTransform

end RelativeStrictTransform

end AffineBlowupChart

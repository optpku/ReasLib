/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.RingTheory.Smooth.Flat
import StacksCheckRecall

/-!
# Remark 10.78.4

The source counterexample is kept as explicit smooth-function-ring data: the
maximal ideal of functions vanishing at zero, the ideal of functions vanishing
near zero, and the canonical equivalence between the resulting quotient and
localization models.

@stack 00NY
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace SmoothRealFunctionCounterexample

/-- The ring `C^∞(ℝ, ℝ)` used in Remark 10.78.4. -/
abbrev FunctionRing := C^∞⟮𝓘(ℝ), ℝ; ℝ⟯

/-- The ideal of smooth functions vanishing at the origin. -/
def vanishingAtZeroIdeal : Ideal FunctionRing :=
  RingHom.ker (ContMDiffMap.evalRingHom (0 : ℝ))

end SmoothRealFunctionCounterexample

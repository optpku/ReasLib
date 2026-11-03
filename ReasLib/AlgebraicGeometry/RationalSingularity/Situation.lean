/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Modification
public import ReasLib.AlgebraicGeometry.Scheme.Normal
public import ReasLib.RingTheory.Normal.RationalSingularity

/-!
# Rational-singularity situations

This file packages the standard setup for a rational surface singularity and a
normal modification together with an enumeration of the special-fibre
components.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.RationalSingularity

namespace Situation

variable (A : Type u) [CommRing A] [IsDomain A] 

end Situation

end AlgebraicGeometry.RationalSingularity

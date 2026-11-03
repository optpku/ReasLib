/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Final
public import ReasLib.AlgebraicGeometry.Scheme.Limit.AbsoluteNoetherianApproximation
public import ReasLib.AlgebraicGeometry.Scheme.Limit.Preservation.Yoneda
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Noetherian

/-!
# Relative Noetherian approximation

This file records simultaneous finite-type approximations of the source and target of a
morphism between quasi-compact, quasi-separated schemes.
-/

@[expose] public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Limit

end AlgebraicGeometry.Scheme.Limit

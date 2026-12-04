/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.StandardTame
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.RegularCartierExtension
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Tame ramification and étale neighborhoods

This module gathers imports for the study of tame ramification along Cartier
divisors. It re-exports the uniformizer-root construction, material on extending
finite étale covers over regular schemes and on complements of effective Cartier
divisors, and the category of pointed étale neighborhoods.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.FiniteEtale

end AlgebraicGeometry.Scheme.FiniteEtale

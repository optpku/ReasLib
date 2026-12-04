/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Over

/-!
# Smooth morphisms and categories over a base

This module re-exports smooth morphisms, their affine-local description by standard
smooth ring maps, and stability under base change. It also gathers local finite type
for scheme morphisms and the construction of limits in categories over a fixed
object from wide pullbacks.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry

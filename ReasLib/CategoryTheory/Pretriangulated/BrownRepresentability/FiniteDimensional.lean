/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.Generation.Compact
public import ReasLib.CategoryTheory.Pretriangulated.CompactObject.Closure
public import ReasLib.CategoryTheory.Linear.Opposite
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Triangulated.Opposite.Pretriangulated
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Imports for finite-dimensional Brown representability

This module re-exports compact generation and closure properties of compact objects in
pretriangulated categories. It also brings together the linear Yoneda embedding, linear and
pretriangulated structures on opposite categories, the abelian category of modules, and the
finite-dimensionality predicate for vector spaces.
-/

@[expose] public section

open CategoryTheory.Limits
open Opposite
open scoped CategoryTheory.Pretriangulated.Opposite

universe w v u

namespace CategoryTheory.BrownRepresentability

end CategoryTheory.BrownRepresentability

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.SerreFunctor.HomDual
public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Imports for Serre functor representability

This module re-exports the maps induced by dualizing composition on Hom spaces,
along with the theory of linear functors and the Yoneda embedding. It also
exports triangulated categories and the definitions for finite-dimensional
vector spaces.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.SerreFunctor

variable {T : Type u} [Category.{v} T] [Preadditive T]

end CategoryTheory.SerreFunctor

end

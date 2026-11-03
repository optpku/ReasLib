/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.AdjointFactorization.Fiber
public import ReasLib.CategoryTheory.Fibered.Presheaf
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Presheaves on an adjoint factorization

The source endpoint of the adjoint factorization acts on coefficient presheaves by
precomposition.  This construction is independent of the coefficient category and of any
subsequent fiberwise homology theory.
-/

@[expose] public section

open CategoryTheory

universe u v w a b

namespace CategoryTheory.FiberedCategoryOver.AdjointFactorization

variable {B : Type u} [Category.{v} B]
variable {X Y : FiberedCategoryOver.{u, v, w, w} B}
variable {A : Type a} [Category.{b} A]

end CategoryTheory.FiberedCategoryOver.AdjointFactorization

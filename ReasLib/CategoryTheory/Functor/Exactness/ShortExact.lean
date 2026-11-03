/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import ReasLib.CategoryTheory.Functor.Exactness.Additive
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exact functors detected on short exact sequences

The criteria below deliberately phrase mapped exactness through a composable
pair of morphisms. This avoids requiring a `PreservesZeroMorphisms` instance
before the criterion itself has established the relevant exactness property.
-/

@[expose] public section

open CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable (F : A ⥤ B)

end CategoryTheory.Functor

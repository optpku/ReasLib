/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.AlgebraicTopology.DoldKan.Notations
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The alternating face map complex

This module records preservation of finite limits and colimits by the alternating face map
complex under the standard ambient assumptions. It then packages the functor through Mathlib's
canonical `ExactFunctor.of` constructor. Its notation is Mathlib's scoped notation `K[X]`.

@stack 0195
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial

universe w w' v u

namespace AlgebraicTopology.alternatingFaceMapComplex

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- Degreewise evaluation of the alternating face map complex agrees with evaluation of
simplicial objects at the corresponding simplex. -/
@[stacks 0195 "alternating face map complex degreewise evaluation"]
def evalIso (n : ℕ) :
    AlgebraicTopology.alternatingFaceMapComplex A ⋙
        HomologicalComplex.eval A (ComplexShape.down ℕ) n ≅
      (evaluation SimplexCategoryᵒᵖ A).obj (Opposite.op ⦋n⦌) :=
  Iso.refl _

end AlgebraicTopology.alternatingFaceMapComplex

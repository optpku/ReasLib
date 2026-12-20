/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.PreservesLimits
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import ReasLib.CategoryTheory.Pretriangulated.Generation.Compact
public import ReasLib.CategoryTheory.Pretriangulated.Functor.TriangulatedStructure
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Brown Representability from a Detecting Factorization Set

This leaf isolates the abstract Brown-representability criterion from the
construction of one particular telescope or approximation tower.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open Opposite

universe v u

namespace CategoryTheory

namespace BrownRepresentability

section

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasCountableCoproducts D]

/-- Stacks 0GYG, Lemma 13.39.1: a set of objects satisfies the Brown-representability hypotheses
when it detects nonzero objects and maps from its members into countable coproducts factor
componentwise through countable coproducts of its members. -/
@[stacks 0GYG]
structure IsSet (S : Set D) : Prop where
  /-- Every nonzero object receives a nonzero morphism from a member of the set. -/
  detects_nonzero_objects {X : D} (hX : ¬ IsZero X) :
    ∃ E : D, E ∈ S ∧ ∃ f : E ⟶ X, f ≠ 0
  /-- Maps from a member into a countable coproduct factor componentwise through members. -/
  factors_through_countable_coproducts (X : ℕ → D) {E : D} (hE : E ∈ S) (α : E ⟶ ∐ X) :
    ∃ (E' : ℕ → D), (∀ n : ℕ, E' n ∈ S) ∧
      ∃ (β : ∀ n : ℕ, E' n ⟶ X n) (γ : E ⟶ ∐ E'),
        γ ≫ Limits.Sigma.map β = α

end

section

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [HasCoproducts.{max u v} D]

end

end BrownRepresentability

namespace Functor.Brown

universe v₁ v₂ u₁ u₂

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  [HasZeroObject D] [HasZeroObject D']
  [HasShift D ℤ] [HasShift D' ℤ]
  [Preadditive D] [Preadditive D']
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Pretriangulated D] [Pretriangulated D']

variable [_root_.CategoryTheory.IsTriangulated D]
  [_root_.CategoryTheory.IsTriangulated D']
  [HasCoproducts.{max u₁ v₁} D]

namespace Compact

end Compact

namespace Set

end Set

end Functor.Brown

end CategoryTheory

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import ReasLib.CategoryTheory.Monoidal.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exact sequences and flat objects in monoidal abelian categories

The flatness lemmas needed for module presheaves and module sheaves are categorical.  Their
natural setting is an abelian monoidal category with additive tensor, right-exact fixed-factor
tensor functors, and enough flat objects.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory

/-- Exactness data for a right-augmented sequence
`⋯ ⟶ F 2 ⟶ F 1 ⟶ F 0 ⟶ Q ⟶ 0`. -/
@[stacks 03EZ "right-augmented exactness"]
structure RightAugmentedExact
    {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    (F : ℕ → C) (d : ∀ n, F (n + 1) ⟶ F n)
    (Q : C) (q : F 0 ⟶ Q) : Prop where
  /-- Consecutive differentials compose to zero. -/
  d_comp_d : ∀ n, d (n + 1) ≫ d n = 0
  /-- The last differential composes trivially with the augmentation. -/
  d_comp_q : d 0 ≫ q = 0
  /-- The sequence is exact at every positive-resolution term. -/
  exact_succ : ∀ n,
    (ShortComplex.mk (d (n + 1)) (d n) (d_comp_d n)).Exact
  /-- The sequence is exact at the degree-zero resolution term. -/
  exact_zero : (ShortComplex.mk (d 0) q d_comp_q).Exact
  /-- The augmentation is an epimorphism. -/
  epi_q : Epi q

namespace MonoidalCategory

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable [EnoughFlatObjects C]
variable [∀ X : C, PreservesFiniteColimits (tensorRight X)]

end MonoidalCategory

namespace RightAugmentedExact

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable [EnoughFlatObjects C]
variable [∀ X : C, PreservesFiniteColimits (tensorRight X)]

end RightAugmentedExact

namespace ShortComplex

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C]
variable [∀ X : C, PreservesFiniteColimits (tensorRight X)]

end ShortComplex

end CategoryTheory

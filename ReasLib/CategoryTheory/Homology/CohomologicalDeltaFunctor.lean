/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/Abelian/DeltaFunctor/Basic.lean
-/

module

public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomological Delta Functors

This module owns the general category-theoretic interface for cohomological
delta functors.  It is formulated for preadditive categories and short exact
sequences, independently of the derived-category or sheaf-theoretic settings
that supply such functors.
-/

@[expose] public section

namespace CategoryTheory

open ComposableArrows

universe vA uA vB uB

/-- A cohomological delta functor from `A` to `B` consists of additive degreewise
functors, connecting morphisms on short exact
sequences, and the associated long-exactness and naturality data. -/
@[stacks 010Q]
structure CohomologicalDeltaFunctor (A : Type uA) [Category.{vA} A] [Preadditive A]
    (B : Type uB) [Category.{vB} B] [Preadditive B] where
  /-- The additive functor in each nonnegative degree. -/
  F : ℕ → A ⥤+ B
  /-- The connecting morphism associated to a short exact sequence in degree `n`. -/
  δ ⦃S : ShortComplex A⦄ (hS : S.ShortExact) (n : ℕ) :
    (F n).obj.obj S.X₃ ⟶ (F (n + 1)).obj.obj S.X₁
  /-- The degree-zero image of the first map of a short exact sequence is monic. -/
  mono_map_f_zero ⦃S : ShortComplex A⦄ (hS : S.ShortExact) : Mono ((F 0).obj.map S.f)
  /-- The standard five-arrow window in the induced long exact sequence is exact. -/
  exact₅ ⦃S : ShortComplex A⦄ (hS : S.ShortExact) (n : ℕ) :
    (mk₅ ((F n).obj.map S.f) ((F n).obj.map S.g) (δ hS n)
      ((F (n + 1)).obj.map S.f) ((F (n + 1)).obj.map S.g)).Exact
  /-- The connecting morphisms are natural in morphisms of short exact sequences. -/
  δ_naturality ⦃S T : ShortComplex A⦄ (hS : S.ShortExact) (hT : T.ShortExact)
      (φ : S ⟶ T) (n : ℕ) :
    CommSq ((F n).obj.map φ.τ₃) (δ hS n) (δ hT n) ((F (n + 1)).obj.map φ.τ₁)

namespace CohomologicalDeltaFunctor

variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable {B : Type uB} [Category.{vB} B] [Preadditive B]

/-- A morphism of cohomological delta functors is a family of degreewise natural
transformations compatible with all connecting morphisms. -/
@[ext, stacks 010R]
structure Hom (F G : CohomologicalDeltaFunctor A B) where
  /-- The degreewise natural transformations. -/
  app (n : ℕ) : (F.F n).obj ⟶ (G.F n).obj
  /-- Compatibility of the degreewise transformations with connecting morphisms. -/
  comm ⦃S : ShortComplex A⦄ (hS : S.ShortExact) (n : ℕ) :
    CommSq ((app n).app S.X₃) (F.δ hS n) (G.δ hS n) ((app (n + 1)).app S.X₁)

/-- A cohomological delta functor is universal when every degree-zero natural
transformation out of it extends uniquely to a morphism of delta functors. -/
@[stacks 010S]
class IsUniversal (F : CohomologicalDeltaFunctor A B) : Prop where
  /-- The universal degree-zero extension property. -/
  existsUnique_hom (G : CohomologicalDeltaFunctor A B) (t : (F.F 0).obj ⟶ (G.F 0).obj) :
    ∃! τ : Hom F G, τ.app 0 = t

end CohomologicalDeltaFunctor

end CategoryTheory

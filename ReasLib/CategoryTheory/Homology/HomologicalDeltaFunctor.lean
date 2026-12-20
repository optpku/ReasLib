/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Homological Delta Functors

This module is the homological (lower-indexed) companion of
`CohomologicalDeltaFunctor`.  It is independent of resolutions and derived categories, so a
source can state universal homological comparisons before choosing a computational model.
-/

@[expose] public section

namespace CategoryTheory

open ComposableArrows

universe vA uA vB uB

/-- 010Q (homological form): a homological delta functor consists of additive degreewise functors,
connecting morphisms, the long-exactness window, and naturality for short exact sequences. -/
@[stacks 010Q "homological delta functor"]
structure HomologicalDeltaFunctor (A : Type uA) [Category.{vA} A] [Preadditive A]
    (B : Type uB) [Category.{vB} B] [Preadditive B] where
  /-- The additive functor in each homological degree. -/
  F : ℕ → A ⥤+ B
  /-- The connecting morphism from degree `n + 1` on the third term to degree `n` on the first. -/
  δ ⦃S : ShortComplex A⦄ (hS : S.ShortExact) (n : ℕ) :
    (F (n + 1)).obj.obj S.X₃ ⟶ (F n).obj.obj S.X₁
  /-- The degree-zero image of the quotient map of a short exact sequence is epic. -/
  epi_map_g_zero ⦃S : ShortComplex A⦄ (hS : S.ShortExact) : Epi ((F 0).obj.map S.g)
  /-- The standard five-arrow window in the induced long exact sequence is exact. -/
  exact₅ ⦃S : ShortComplex A⦄ (hS : S.ShortExact) (n : ℕ) :
    (mk₅ ((F (n + 1)).obj.map S.f) ((F (n + 1)).obj.map S.g) (δ hS n)
      ((F n).obj.map S.f) ((F n).obj.map S.g)).Exact
  /-- The connecting morphisms are natural in morphisms of short exact sequences. -/
  δ_naturality ⦃S T : ShortComplex A⦄ (hS : S.ShortExact) (hT : T.ShortExact)
      (φ : S ⟶ T) (n : ℕ) :
    CommSq ((F (n + 1)).obj.map φ.τ₃) (δ hS n) (δ hT n) ((F n).obj.map φ.τ₁)

namespace HomologicalDeltaFunctor

variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable {B : Type uB} [Category.{vB} B] [Preadditive B]

/-- A homological delta functor coerces to its family of degreewise additive functors. -/
instance : CoeFun (HomologicalDeltaFunctor A B) (fun _ ↦ ℕ → A ⥤+ B) where
  coe T := T.F

/-- A morphism of homological delta functors is degreewise natural and connecting-compatible. -/
@[ext, stacks 010R "morphism of homological delta functors"]
structure Hom (F G : HomologicalDeltaFunctor A B) where
  /-- The degreewise natural transformations. -/
  app (n : ℕ) : (F n).obj ⟶ (G n).obj
  /-- Compatibility with connecting morphisms. -/
  comm ⦃S : ShortComplex A⦄ (hS : S.ShortExact) (n : ℕ) :
    CommSq ((app (n + 1)).app S.X₃) (F.δ hS n) (G.δ hS n) ((app n).app S.X₁)

namespace Hom

end Hom

namespace IsUniversal

end IsUniversal

end HomologicalDeltaFunctor

end CategoryTheory

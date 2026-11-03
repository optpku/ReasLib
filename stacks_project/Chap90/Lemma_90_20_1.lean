/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.FormalDeformation.DeformationCategory.TwoFibreProduct
public import ReasLib.AlgebraicGeometry.FormalDeformation.DeformationCategory.ExactSequence

/-!
# Two-fibre products of deformation categories

The two-fibre product is a deformation category, and its canonical six-term
sequence of infinitesimal automorphism spaces and tangent spaces is exact.
-/

@[expose] public section

open CategoryTheory Functor CofiberedCategoryOver.Groupoids
open CategoryTheory.BasedFunctor
open scoped Bicategory

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/- Lemma 90.20.1 (1): the two-fibre product of a cospan of deformation categories
is a deformation category. -/

/- Lemma 90.20.1 (2): the canonical six-term sequence of infinitesimal automorphism
spaces and tangent spaces is exact; binary products represent the finite direct sums. -/


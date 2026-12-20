/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Coproduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normalization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation

/-!
# Coproducts of relative normalizations

The coproduct of two relative-normalization factorizations of the restrictions of
a morphism along a binary disjoint union is a relative-normalization factorization
of the original morphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The `WalkingPair`-indexed family whose coproduct is the disjoint union of two
algebraic spaces. -/
def normalizationCoproductSummand {S : Scheme.{u}} (X₁ X₂ : AlgebraicSpace S) :
    WalkingPair → AlgebraicSpace S
  | .left => X₁
  | .right => X₂

end AlgebraicGeometry.AlgebraicSpace

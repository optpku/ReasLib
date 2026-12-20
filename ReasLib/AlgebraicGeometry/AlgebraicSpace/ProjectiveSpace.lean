/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints

/-!
# Projective space as an algebraic space

Projective `n`-space over an algebraic space `Y` over a scheme `S` is the fibre product
`Y ×_S P^n_S`, realized as the binary product of functors of points.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- Projective `n`-space over a scheme `S`, viewed as an algebraic space over `S`. -/
def ofScheme (n : ℕ) (S : Scheme.{u}) : AlgebraicSpace S :=
  ofOver (Over.mk (AlgebraicGeometry.ProjectiveSpace.toBase n S))

namespace ProjectiveSpace

end ProjectiveSpace

namespace ProjectiveSpace

end ProjectiveSpace

end AlgebraicGeometry.AlgebraicSpace

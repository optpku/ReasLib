/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Tensor
import StacksCheckRecall

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open CategoryTheory.Sheaf
open CategoryTheory.DerivedCategory

open scoped CategoryTheory.DerivedCategory.DerivedTensor

universe u
/- Lemma 59.92.4: for a quasi-compact and quasi-separated scheme `X`, derived
étale global sections commute with tensoring by the derived constant sheaf of
`K ∈ D⁺(ℤ)`. -/


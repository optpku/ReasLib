/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Intersection.AsymptoticRiemannRoch
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Proposition 33.45.13 (Asymptotic Riemann-Roch): if `X` is a proper scheme of dimension `d`
over a field `k` and `L` is an ample invertible `𝒪_X`-module, then the dimensions of
`Γ(X, L ^⊗ n)` are eventually given by a degree-`d` polynomial whose leading coefficient is
`Intersection.wholeDegree k f L hXdim / d!` and is positive. -/


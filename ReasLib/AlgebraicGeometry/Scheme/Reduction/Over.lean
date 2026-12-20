/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Factorization
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced

/-!
# Reduction of schemes over a base

Relative reduction reuses the absolute construction and records the induced
structure map explicitly in the over category.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Over

/-- The reduction of a scheme over `S`, with its induced structure morphism. -/
@[stacks 0356 "relative reduction"]
noncomputable abbrev reduction {S : Scheme.{u}} (X : CategoryTheory.Over S) :
    CategoryTheory.Over S :=
  Over.mk (Scheme.reductionι X.left ≫ X.hom)

namespace Hom

end Hom

end AlgebraicGeometry.Over

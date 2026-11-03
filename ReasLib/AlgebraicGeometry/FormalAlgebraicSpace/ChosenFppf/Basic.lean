/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenFppf
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Affine

/-!
# Formal algebraic spaces

A sheaf on a chosen big fppf site `(Sch/S)_fppf` is a formal algebraic space when
it admits an étale jointly surjective atlas by affine formal algebraic spaces,
with each chart representable by algebraic spaces, and it satisfies the
coequalizer size condition on that same site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

namespace AlgebraicGeometry

namespace IsFormalAlgebraicSpace

end IsFormalAlgebraicSpace

end AlgebraicGeometry

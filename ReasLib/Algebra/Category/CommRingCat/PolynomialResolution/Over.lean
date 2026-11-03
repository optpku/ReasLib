/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Construction

@[expose] public section

open CategoryTheory
open CommRingCat.Under.PolynomialResolution
open CommRingCat.Under.FreeAlgebra
open Under
open scoped Simplicial

universe u

noncomputable section

namespace CategoryTheory.CommRingCat.Under.PolynomialResolution

variable (A : CommRingCat.{u}) (B : Under A)

end CategoryTheory.CommRingCat.Under.PolynomialResolution

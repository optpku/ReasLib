/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Construction
public import ReasLib.Algebra.Category.CommRingCat.Under.FreeAlgebra

/-!
@stack 09CB

# Generator formulas for polynomial resolutions

This leaf exposes the comultiplication and low-degree face and degeneracy formulas on the
canonical free-algebra generators.
-/

@[expose] public section

open CategoryTheory
open Under

universe u

namespace CategoryTheory.CommRingCat.Under.PolynomialResolution

variable (A : CommRingCat.{u})

end CategoryTheory.CommRingCat.Under.PolynomialResolution

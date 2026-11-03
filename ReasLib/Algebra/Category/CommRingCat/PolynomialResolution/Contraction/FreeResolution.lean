/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Construction
public import ReasLib.Algebra.Category.CommRingCat.Under.FreeAlgebra
public import ReasLib.CategoryTheory.Adjunction.SimplicialResolution.Evaluation

/-!
@stack 08NE

# Contraction of free polynomial resolutions

This leaf owns the structured contraction of the polynomial resolution evaluated on a free
`A`-algebra. The shared resolution and generator data remain in their canonical owner leaves.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.SimplicialObject
open Opposite
open Under
open scoped Simplicial

universe u

namespace CategoryTheory.CommRingCat.Under.PolynomialResolution

variable (A : CommRingCat.{u})

namespace freeResolution

namespace inverse

end inverse

end freeResolution

end CategoryTheory.CommRingCat.Under.PolynomialResolution

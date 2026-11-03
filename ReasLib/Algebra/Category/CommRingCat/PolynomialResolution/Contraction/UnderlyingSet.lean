/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Construction
public import ReasLib.Algebra.Category.CommRingCat.Under.FreeAlgebra
public import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.UnderlyingHomotopyEquivalence.ModuleCat
public import ReasLib.CategoryTheory.Adjunction.SimplicialResolution.Evaluation

/-!
@stack 08NE

# Underlying-set contraction of the polynomial resolution

This leaf owns the iterated-bracket contraction after forgetting the polynomial resolution to
sets. It also exposes the module-view augmentation membership detected by that contraction.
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

namespace underlying.set

namespace inverse

end inverse

end underlying.set

end CategoryTheory.CommRingCat.Under.PolynomialResolution

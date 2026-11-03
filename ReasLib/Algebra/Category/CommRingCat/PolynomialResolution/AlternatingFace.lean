/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Contraction.UnderlyingSet
public import ReasLib.Algebra.Category.CommRingCat.Under.FreeAlgebra
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.AlternatingFace.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
@stack 08NA

# Alternating-face complex of a polynomial resolution

This leaf owns the chain-complex view and its quasi-isomorphic augmentation. Its proof-facing
criterion is the reusable module-view membership theorem from the underlying-set contraction.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.SimplicialObject
open AlgebraicTopology
open Under

universe u

namespace CategoryTheory.CommRingCat.Under.PolynomialResolution

variable (A : CommRingCat.{u})

end CategoryTheory.CommRingCat.Under.PolynomialResolution

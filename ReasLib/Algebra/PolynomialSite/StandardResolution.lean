/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Construction
public import ReasLib.AlgebraicTopology.SimplicialObject.PolynomialAugmentation

/-!
# Standard polynomial resolution as a polynomial-site object

The standard simplicial resolution of `B` over `A` determines an augmentation of
`CommAlgCat A` and a cosimplicial object of `PolynomialSite A B`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.SimplicialObject
open CategoryTheory.CommRingCat.Under.PolynomialResolution
open SSet.modelCategoryQuillen
open Under

universe u

namespace Algebra.PolynomialSite

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

end Algebra.PolynomialSite

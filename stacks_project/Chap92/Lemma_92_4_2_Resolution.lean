/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.PolynomialSite.StandardResolution

/-!
# Standard polynomial resolution as a polynomial-site object

The shared standard resolution supplies the augmentation of `CommAlgCat A` and
the cosimplicial object of `PolynomialSite A B`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.SimplicialObject
open CategoryTheory.CommRingCat.Under.PolynomialResolution
open Algebra
open SSet.modelCategoryQuillen
open Under

universe u

namespace Algebra.PolynomialSite

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

end Algebra.PolynomialSite

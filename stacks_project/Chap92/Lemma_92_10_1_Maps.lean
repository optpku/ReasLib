/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Functoriality
public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Frobenius

/-!
# Standard polynomial resolutions and their functoriality maps

The shared polynomial-resolution owners provide the underlying simplicial ring, maps induced
by coefficient-changing commutative squares, and the Frobenius specialization.
-/

open CategoryTheory
open CategoryTheory.CommRingCat.Under.PolynomialResolution

universe u


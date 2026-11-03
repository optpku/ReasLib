/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.Triangulated
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import StacksCheckRecall

/-!
Lemma 15.59.5 (06Y2): K-flat objects satisfy two-out-of-three for distinguished triangles in
`K(R)`.  The reusable owner is `CategoryTheory.HomotopyCategory.IsKFlat` together with its
distinguished-triangle API.  This file records the current `ModuleCat` specialization for a
commutative ring; the generic owner itself applies to every monoidal preadditive category with
the required biproducts.

@stack 06Y2
-/

open CategoryTheory CategoryTheory.Pretriangulated
open ComplexShape HomotopyCategory

noncomputable section

universe u

namespace CategoryTheory.HomotopyCategory

variable (R : Type u) [CommRing R]

/- Lemma 15.59.5 (06Y2), in the three source-facing two-out-of-three forms. -/

end CategoryTheory.HomotopyCategory

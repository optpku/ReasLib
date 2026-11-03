/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Triangulated K-flat objects in the homotopy category

K-flat objects form a triangulated object property in the homotopy category. Applications to
modules or sheaves should specialize this owner instead of introducing parallel closure APIs.

@stack 06Y2
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Pretriangulated
open ComplexShape

noncomputable section

universe u v

namespace CategoryTheory.HomotopyCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C]

namespace KFlat

end KFlat

namespace IsKFlat

end IsKFlat

end CategoryTheory.HomotopyCategory

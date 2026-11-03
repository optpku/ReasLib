/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.Admissible
public import ReasLib.CategoryTheory.Pretriangulated.Extension
public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Admissible Subcategories and Semiorthogonal Decompositions

The canonical partial-adjoint domains of a full subcategory inclusion are
semiorthogonal extension products.  Keeping these equalities separate from
adjoint existence lets downstream arguments work objectwise before asking for
a global adjoint.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open scoped CategoryTheory.ObjectProperty.ExtensionProductNotation

universe v u

namespace CategoryTheory.ObjectProperty.Admissible

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (A : ObjectProperty D) [A.IsTriangulated]

namespace Right

end Right

namespace Left

end Left

end CategoryTheory.ObjectProperty.Admissible

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.Triangle.Biproduct

@[expose] public section

/-!
# Naturality of Binary Biproducts of Triangles

This leaf contains the componentwise map between binary biproduct triangles and
its computation and naturality interface.
-/

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.Pretriangulated

variable {D : Type u} [Category.{v} D] [HasZeroMorphisms D] [HasShift D ℤ]
  [HasBinaryBiproducts D]

end CategoryTheory.Pretriangulated

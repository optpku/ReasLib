/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Uniqueness of Morphisms of Distinguished Triangles

This leaf packages the Hom-vanishing criteria which determine the middle
component of a morphism of distinguished triangles. Mathlib supplies the
underlying exactness and `Triangle.hom_ext`; the statements here combine those
primitive facts into the downstream-facing uniqueness API.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Pretriangulated.TriangleMorphism

open CategoryTheory.Limits

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
variable {T T' : Triangle D} {φ ψ : T ⟶ T'}

end CategoryTheory.Pretriangulated.TriangleMorphism

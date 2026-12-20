/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Binary Biproducts of Triangles

Mathlib's binaryBiproductTriangle is the split triangle attached to two
objects. This leaf instead constructs the objectwise binary biproduct of two
arbitrary triangles.
-/

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.Pretriangulated

section Basic

variable {D : Type u} [Category.{v} D] [HasZeroMorphisms D] [HasShift D ℤ]
  [HasBinaryBiproducts D]

/-- Stacks 05QS, Lemma 13.4.10: the objectwise binary biproduct of two triangles. -/
@[stacks 05QS, simps!]
def biproductTriangle (T₁ T₂ : Triangle D) : Triangle D :=
  Triangle.mk
    (biprod.map T₁.mor₁ T₂.mor₁)
    (biprod.map T₁.mor₂ T₂.mor₂)
    (biprod.map T₁.mor₃ T₂.mor₃ ≫
      Functor.biprodComparison' (shiftFunctor D (1 : ℤ)) T₁.obj₁ T₂.obj₁)

end Basic

section Bicone

variable {D : Type u} [Category.{v} D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [HasBinaryBiproducts D]

end Bicone

section Distinguished

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [HasBinaryBiproducts D] [Pretriangulated D]

end Distinguished

end CategoryTheory.Pretriangulated

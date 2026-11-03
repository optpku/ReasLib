/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Preadditive.CompactObject
public import ReasLib.CategoryTheory.Pretriangulated.CompactObject.Approximation
public import ReasLib.CategoryTheory.Pretriangulated.Generation.Stage
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Compact Factorizations Through Generating-Family Approximations

This leaf records the finite-subfamily factorization consequences of a
generating-family approximation.  The generated triangulated envelope is owned
by Mathlib; the positive-stage interface is owned by
`ObjectProperty.Generated.stage`.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated

noncomputable section

universe w v u

namespace CategoryTheory

namespace IsGeneratingFamilyApproximation

section

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [HasCoproducts.{max u v w} D]
variable {I : Type w} {E : I → D}

end

end IsGeneratingFamilyApproximation

end CategoryTheory

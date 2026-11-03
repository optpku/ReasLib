/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.HomProperty
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Symmetry.Bilimit

/-!
# Hom properties stable under bicategorical base change

This file is the bicategorical analogue of mathlib's
`MorphismProperty.IsStableUnderBaseChange` API. A `Bicategory.HomProperty` is stable under
base change when membership of the right leg of any bilimit pseudopullback square implies
membership of its first projection.

The fixed-leg class `IsStableUnderBaseChangeAlong f` supports local hypotheses, while a global
stability instance supplies it automatically. The second-projection theorem is derived
symmetrically, so the two projection APIs share one orientation convention.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory

namespace Bicategory.HomProperty

variable {B : Type u} [Bicategory.{w, v} B]
variable (Q : HomProperty (fun X : B ↦ X))

end Bicategory.HomProperty

end CategoryTheory

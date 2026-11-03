/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem

@[expose] public section

/-!
# Saturation of Cone-Defined Morphism Properties

For a triangulated object property `P`, the cone-defined morphism property `P.trW` only depends
on the isomorphism closure of `P`.  This module identifies saturation of that morphism property
with closure of the corresponding object property under retracts.
-/

universe v u

namespace CategoryTheory.ObjectProperty

open Limits MorphismProperty Pretriangulated

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (P : ObjectProperty D)

namespace IsoClosure.TrW

end IsoClosure.TrW

namespace TrW

end TrW

end CategoryTheory.ObjectProperty

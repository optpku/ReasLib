/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Preadditive.CompactObject
public import ReasLib.CategoryTheory.Idempotents.Countable
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import ReasLib.CategoryTheory.Pretriangulated.Generation.Compact
public import Mathlib.CategoryTheory.Triangulated.Generators
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Compact Generators and the Compact Subcategory

This leaf relates weak generation in a compactly generated triangulated
category to classical generation inside its full subcategory of compact
objects.  The ambient generator predicates remain the canonical Mathlib
object-property predicates.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory

section

variable {D : Type u} [Category.{v} D] [HasShift D ℤ] [Preadditive D]
  [HasCoproducts.{max u v} D]

/-- An object weakly generates the compact objects when every nonzero compact object receives a
nonzero morphism from an integer shift of it.  This ambient formulation avoids changing
universes merely to bundle the compact full subcategory. -/
@[stacks 09SS "weak generation of compact objects"]
def IsWeakGeneratorOfCompacts (E : D) : Prop :=
  ∀ ⦃K⦄, IsCompactObject K → ¬ IsZero K →
    ∃ (n : ℤ) (f : E ⟶ K⟦n⟧), f ≠ 0

namespace IsCompactObject

end IsCompactObject

end

section

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]
  [HasCoproducts.{max u v} D] [IsTriangulated D]

/-- An object classically generates the compact objects when every compact object lies in its
Mathlib triangulated envelope.  Keeping this relation in the ambient category makes it usable
without a universe lift of the bundled compact full subcategory. -/
@[stacks 09SS "classical generation of compact objects"]
def IsClassicalGeneratorOfCompacts (E : D) : Prop :=
  (IsCompactObject : ObjectProperty D) ≤ (ObjectProperty.singleton E).triangEnvelope

namespace IsCompactObject

end IsCompactObject

end

end CategoryTheory

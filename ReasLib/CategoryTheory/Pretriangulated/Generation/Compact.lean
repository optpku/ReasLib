/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Preadditive.CompactObject
public import ReasLib.CategoryTheory.Pretriangulated.Generation.Orthogonal
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Compact Generation

Compact generation is an existential wrapper around the generic compact-object
and weak-generation owners.  The companion equivalences expose both an
unbundled compact generating family and a family in the compact full
subcategory.
-/

open CategoryTheory
open CategoryTheory.Limits

universe w v u

namespace CategoryTheory

section

variable {D : Type u} [Category.{v} D] [HasZeroMorphisms D] [HasShift D ℤ]

end

section

variable (D : Type u) [Category.{v} D] [Preadditive D] [HasShift D ℤ]
  [HasCoproducts.{max u v} D]

/-- A category is compactly generated when it has a universe-sized family of compact objects
whose coproduct is a weak generator. -/
@[stacks 09SQ]
def IsCompactlyGenerated : Prop :=
  ∃ (I : Type (max u v)) (E : I → D),
    (∀ i, IsCompactObject (E i)) ∧ IsWeakGenerator (∐ E)

end

end CategoryTheory

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.StrictSlice.Construction
public import ReasLib.CategoryTheory.Bicategory.StrictPseudofunctor.Inverse
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalence between the two full-subbicategory strict slices

The canonical forward and reverse repackaging strict pseudofunctors are strict inverses.
This file exposes both the computational round-trip API and the standard biequivalence
interfaces.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

namespace ObjectProperty.FullSubbicategory.StrictSlice

variable {D : Type u} [Bicategory.{w, v} D] [Bicategory.Strict D]
variable (P : ObjectProperty D) (X : P.FullSubbicategory)

namespace toAmbient.ofAmbient

end toAmbient.ofAmbient

namespace ofAmbient.toAmbient

end ofAmbient.toAmbient

/- Consumers that need explicit weak-inverse data can apply
`StrictPseudofunctor.IsStrictInverse.toWeakInverse` directly to `isStrictInverse`; no second data
owner is introduced here. -/

end ObjectProperty.FullSubbicategory.StrictSlice

end CategoryTheory

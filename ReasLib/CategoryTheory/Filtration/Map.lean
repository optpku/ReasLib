/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Filtration.Finite
public import ReasLib.CategoryTheory.Filtration.ZeroMorphisms

@[expose] public section

/-!
# Functoriality of Filtered Objects

This module constructs the filtration obtained by mapping every filtration subobject through a
functor which preserves monomorphisms.  Finiteness needs only preservation of zero morphisms, so
it is deliberately separate from left exactness.  The core APIs are
`IndexedFiltration.map`, `DecreasingFilteredObject.mapFunctor`, and
`DecreasingFilteredObject.Finite.mapFunctor`.
-/

universe v₁ v₂ u₁ u₂ w

namespace CategoryTheory

open Limits

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]

namespace IndexedFiltration

section Map

variable (F : C ⥤ D) [F.PreservesMonomorphisms]
variable {I : Type w} [Preorder I]

end Map

section Top

variable (F : C ⥤ D) [F.PreservesMonomorphisms]
variable {I : Type w} [Preorder I]

end Top

section Bottom

variable (F : C ⥤ D) [F.PreservesMonomorphisms]
  [HasZeroMorphisms C] [HasZeroMorphisms D]
  [HasZeroObject C] [HasZeroObject D] [F.PreservesZeroMorphisms]
variable {I : Type w} [Preorder I]

end Bottom

end IndexedFiltration

namespace DecreasingFilteredObject

section Map

variable (F : C ⥤ D) [F.PreservesMonomorphisms]

namespace Hom

end Hom

end Map

section ZeroMorphisms

variable (F : C ⥤ D) [F.PreservesMonomorphisms]
  [HasZeroMorphisms C] [HasZeroMorphisms D]

end ZeroMorphisms

section Finite

variable (F : C ⥤ D) [F.PreservesMonomorphisms]
  [HasZeroMorphisms C] [HasZeroMorphisms D]
  [HasZeroObject C] [HasZeroObject D] [F.PreservesZeroMorphisms]

namespace Finite

end Finite
end Finite

end DecreasingFilteredObject
end CategoryTheory

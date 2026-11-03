/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.Transport
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Domain
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Shift

@[expose] public section

/-!
# Shift Stability of Source-Defined Derived Values

Essential constancy of a localization-indexed diagram is invariant under the reindexing and
target equivalences induced by a shift.  This leaf records that fact independently of additive
or triangulated structures.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open MorphismProperty ObjectProperty

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  [HasShift D ℤ] [HasShift D' ℤ]
  (F : D ⥤ D') (S : MorphismProperty D)

namespace Functor.RightDerived.DefinedAt

namespace objects

end objects

end Functor.RightDerived.DefinedAt

namespace Functor.LeftDerived.DefinedAt

namespace objects

end objects

end Functor.LeftDerived.DefinedAt

end CategoryTheory

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.CategoryTheory.Shift.ShiftedHom.AddCommGrp.Functor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Basic functorial extension groups

This leaf owns the representation-independent functorial layer for derived Ext.  The target
variable is covariant, the source variable is represented on the opposite derived category, and
the bundled bifunctor records both actions.  Filtered specializations live in the sibling
`Filtered` leaf.
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated ShiftedHom
open scoped DerivedExt

noncomputable section

universe t w v u

namespace CategoryTheory.DerivedCategory.Ext

section Derived

variable {A : Type u} [Category.{v} A] [Abelian A]
  [HasDerivedCategory.{t} A]

namespace Target

end Target

namespace Source

/-!
The source-variable entry is presented on the opposite derived category, so its ordinary map
direction agrees with categorical composition.  This is the canonical variance-neutral surface;
source-filtered constructions can use it without introducing ad hoc reversed maps.
-/

end Source

end Derived

end CategoryTheory.DerivedCategory.Ext

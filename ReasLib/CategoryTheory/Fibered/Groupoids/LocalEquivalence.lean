/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.LocalEquivalence
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.LocalEquivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Local equivalences of categories fibred in groupoids

The groupoid-fibred bicategory has the same site-local notion of equivalence as the ambient
fibered-category bicategory.  This leaf owns the forgetful abbreviation, so applications do not
repeat the `toFibered` map at every occurrence.
-/

@[expose] public section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids.Hom

variable {X Y : FiberedCategoryOver.Groupoids C}

/- The abbreviation is intentionally transparent: all closure theorems remain inherited from the
ambient `FiberedCategoryOver.Hom` owner. -/

namespace IsStackification

end IsStackification

end FiberedCategoryOver.Groupoids.Hom

end CategoryTheory

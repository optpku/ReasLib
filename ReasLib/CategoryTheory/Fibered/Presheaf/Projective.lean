/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Presheaf
public import ReasLib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projective preservation for fiber-presheaf reindexing

This leaf isolates the projective hypothesis used by derived category homology. The underlying
restriction and reindexing operations remain independent of projective objects.
-/

@[expose] public section

open CategoryTheory

universe u v w vS a b

namespace CategoryTheory.FiberedCategoryOver.Presheaf

variable {C : Type u} [Category.{v} C]
variable (X : FiberedCategoryOver.{u, v, w, vS} C)
variable (A : Type a) [Category.{b} A]

end CategoryTheory.FiberedCategoryOver.Presheaf

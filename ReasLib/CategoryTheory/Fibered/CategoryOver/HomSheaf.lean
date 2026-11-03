/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.HomPresheaf
public import ReasLib.CategoryTheory.Sites.Descent.HomSheaf.StrongTrans
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hom-sheaf maps of morphisms of fibred categories

When the source and target fiber pseudofunctors are prestacks, the canonical Hom-presheaf map
of a morphism of fibred categories is naturally a morphism of Hom-sheaves. This file exposes that
bundled map and the sheaf-level full-faithfulness criterion.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory

namespace FiberedCategoryOver.Hom

variable {C : Type u} [Category.{v} C]
variable {X Y Z : FiberedCategoryOver.{u, v, uS, vS} C}

end FiberedCategoryOver.Hom

end CategoryTheory

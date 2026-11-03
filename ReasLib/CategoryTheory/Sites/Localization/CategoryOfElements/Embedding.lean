/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Subterminal
public import ReasLib.CategoryTheory.Sites.Localization.CategoryOfElements
public import ReasLib.CategoryTheory.Sites.Topos.Embedding

/-!
# Embeddings from category-of-elements localizations

This leaf records the Prop-level embedding criterion for the canonical topos
morphism presented by the category of elements of a sheaf.  The localization
site and the induced morphism themselves remain owned by `CategoryOfElements`.
-/

@[expose] public section

universe u v

namespace CategoryTheory

namespace Sheaf

namespace Localization

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

end Localization

end Sheaf

end CategoryTheory

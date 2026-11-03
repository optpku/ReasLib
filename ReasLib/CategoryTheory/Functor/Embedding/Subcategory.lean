/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Widesubcategory
public import ReasLib.CategoryTheory.Functor.Embedding

/-!
# Embeddings of canonical subcategories

This file records the equality-sensitive embedding instances for the standard full- and
wide-subcategory inclusions. They are separated from the core predicate so users of
`Functor.IsEmbedding` do not need to import either subcategory construction.
-/

@[expose] public section

namespace CategoryTheory

universe v u

namespace ObjectProperty.FullSubcategory

variable {C : Type u} [Category.{v} C]
variable {P Q : ObjectProperty C}

end ObjectProperty.FullSubcategory

namespace WideSubcategory

variable {C : Type u} [Category.{v} C]

end WideSubcategory

end CategoryTheory

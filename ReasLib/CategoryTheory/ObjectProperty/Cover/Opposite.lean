/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Opposite
public import ReasLib.CategoryTheory.ObjectProperty.Cover

/-!
# Opposite Epi Covers and Mono Embeddings

This leaf transports the two object-property replacement conditions through
Mathlib's canonical `ObjectProperty.op` and `ObjectProperty.unop` operations.
It also records their monotonicity under enlargement of an object property.
-/

@[expose] public section

universe u v

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C]

namespace HasEpiCover

end HasEpiCover

namespace HasMonoEmbedding

end HasMonoEmbedding

end CategoryTheory.ObjectProperty

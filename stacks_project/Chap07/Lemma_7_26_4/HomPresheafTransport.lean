/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.BaseChange
public import ReasLib.CategoryTheory.Sites.Descent.PullHom.Computations

/-!
# Hom-presheaf transport recall

The reusable owner for the former coercion-heavy normal forms is the canonical
Hom-presheaf base-change API together with `pullHom` composition calculations.
-/

@[expose] public section


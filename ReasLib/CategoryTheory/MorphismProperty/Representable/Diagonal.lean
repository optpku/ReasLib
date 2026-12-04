/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Limits.Preserves.Yoneda

/-!
# Relative representability and diagonal morphisms

This module reexports Mathlib's theory of relatively representable morphisms, including
criteria that relate relative representability of `X ⟶ X × X` to that of maps `F.obj A ⟶ X`
for a full functor `F` with suitable limit preservation. It also reexports the Yoneda
colimit results, including preservation of presheaf colimits by the hom functor out of a
representable presheaf.
-/

@[expose] public section

namespace CategoryTheory

open Limits

universe u v

namespace Functor.relativelyRepresentable

end Functor.relativelyRepresentable

end CategoryTheory

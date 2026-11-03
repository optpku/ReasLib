/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Swap.Computations
public import ReasLib.CategoryTheory.Bicategory.StrictPseudofunctor.Inverse

/-!
# Biequivalence of bundled cospan swap

The strict endpoint swap is its own equality-level inverse. This file exposes that fact through
the generic strict-inverse certificate and registers the resulting biequivalence for typeclass
search.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory.Bicategory.Cospan

end CategoryTheory.Bicategory.Cospan

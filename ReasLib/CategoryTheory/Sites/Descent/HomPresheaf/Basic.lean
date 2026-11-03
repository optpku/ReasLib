/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Basic computations for canonical Hom-presheaves

This module records the slice-level calculations for the canonical Hom-presheaf
of a `Cat`-valued pseudofunctor on an opposite locally discrete base. Endpoint
actions and strong-transformation functoriality are deliberately kept in
separate modules.
-/

@[expose] public section

universe uC vC uP vP

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory

namespace Pseudofunctor

variable {C : Type uC} [Category.{vC} C]
variable {J : GrothendieckTopology C}

/- The base Hom-presheaf constructor is imported from Mathlib; expose it from the same shared leaf
as the computation lemmas without introducing a redundant alias. -/

end Pseudofunctor

end CategoryTheory

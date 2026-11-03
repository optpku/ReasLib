/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.Basic
public import ReasLib.CategoryTheory.Comma.Over.Map

/-!
# Base change for canonical Hom-presheaves

This module records the pointwise forms of the canonical base-change
isomorphism for Hom-presheaves.  They are independent of a chosen fibred
category and are therefore stated for an arbitrary `Cat`-valued
pseudofunctor on an opposite locally discrete base.
-/

@[expose] public section

universe uC vC uP vP

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory

namespace Pseudofunctor

variable {C : Type uC} [Category.{vC} C]

end Pseudofunctor

end CategoryTheory

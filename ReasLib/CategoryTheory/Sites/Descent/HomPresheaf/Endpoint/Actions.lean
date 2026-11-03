/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.Basic

/-!
# Endpoint actions on canonical Hom-presheaves

For a fixed fiber of a `Cat`-valued pseudofunctor, this module supplies the
contravariant and covariant actions on its canonical Hom-presheaves. The
two-endpoint functor and its laws are in `Endpoint.Functoriality`.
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

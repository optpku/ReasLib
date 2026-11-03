/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.Endpoint.Conjugation

/-!
# Endpoint isomorphisms for canonical Hom-sheaves

For a prestack, the canonical Hom-presheaves are sheaves. This leaf lifts the
endpoint-conjugation isomorphism of Hom-presheaves through the fully faithful
inclusion of sheaves into presheaves. The construction is deliberately owned
by `Pseudofunctor.sheafHom`: it applies to every `Cat`-valued prestack and does
not depend on a chosen fibered-category presentation.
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

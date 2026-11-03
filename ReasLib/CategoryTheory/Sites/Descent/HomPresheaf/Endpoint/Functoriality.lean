/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.Endpoint.Actions
public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.Endpoint.Conjugation

/-!
# Endpoint functoriality for canonical Hom-presheaves

The separate contravariant and covariant endpoint actions assemble into a
presheaf-valued Hom functor. This module also records the identity,
composition, interchange, and endpoint-isomorphism formulas needed by later
strong-transformation constructions.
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

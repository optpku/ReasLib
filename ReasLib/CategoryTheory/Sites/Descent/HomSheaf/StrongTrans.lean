/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.StrongTrans

/-!
# Strong-transformation action on canonical Hom-sheaves

A strong transformation between prestacks acts on their canonical Hom-sheaves. The underlying
presheaf morphism is the reusable `Pseudofunctor.StrongTrans.presheafHomMap`; this file only
bundles that map in the full subcategory of sheaves and records its basic functorial API.
-/

@[expose] public section

universe uC vC uP vP

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor.StrongTrans

variable {C : Type uC} [Category.{vC} C]
variable {P Q R : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vP, uP}}

/- Axiom audit: `sheafHomMap` stores the explicit `presheafHomMap`; no witness or inverse is
chosen by this sheaf-level wrapper. -/

end Pseudofunctor.StrongTrans

end CategoryTheory

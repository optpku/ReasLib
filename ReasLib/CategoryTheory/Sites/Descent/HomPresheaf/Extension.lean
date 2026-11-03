/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Localization
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Functor.Induced
public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.StrongTrans

/-!
# Extending morphisms along locally equivalent Hom-presheaves

A strong transformation whose maps on canonical Hom-presheaves are local
equivalences admits a canonical extension of every map into a prestack.  The
extension is first exposed as a map of presheaves, then evaluated on the
identity slice and packaged as a functor from the induced category.
-/

@[expose] public section

universe uC vC uP vP

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor.StrongTrans

variable {C : Type uC} [Category.{vC} C]
variable {P Q R : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vP, uP}}
variable {J : GrothendieckTopology C}

end Pseudofunctor.StrongTrans

end CategoryTheory

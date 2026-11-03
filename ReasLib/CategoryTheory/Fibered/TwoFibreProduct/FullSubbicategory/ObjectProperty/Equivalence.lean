/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Pseudofunctor.Construction
public import ReasLib.CategoryTheory.Bicategory.Equivalence.ObjectProperty

/-!
# Object-property transport along cospan equivalences

This leaf contains the general equivalence-invariance API for explicit two-fibre-product
apices in a full subbicategory.
-/

@[expose] public section

universe u v w vB

namespace CategoryTheory

open BasedCategory Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace TwoFibreProduct

variable {P : ObjectProperty
  (BasedCategory.{max v vB, max w (max u (max v vB))} C)}

namespace ObjectProperty

end ObjectProperty

end TwoFibreProduct

end CategoryTheory

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DisplayedCategory.NatTrans
public import ReasLib.CategoryTheory.DisplayedCategory.Based.Total

/-!
# Based-category bridges for displayed data

Same-base displayed functors and arbitrary-base displayed functors over identity transformations can
be consumed by Mathlib's based-category API.  This leaf keeps those bridges separate from the
dependent definitions themselves.
-/

@[expose] public section

namespace CategoryTheory

universe v u v' u'

variable {C : Type u} [Category.{v} C]
variable {D E : DisplayedCategory C}
variable {Φ Ψ : DisplayedFunctor D E (𝟭 C)}

namespace DisplayedFunctor

end DisplayedFunctor

namespace DisplayedNatTrans

end DisplayedNatTrans

end CategoryTheory

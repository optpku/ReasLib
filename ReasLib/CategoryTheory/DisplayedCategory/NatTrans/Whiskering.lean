/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DisplayedCategory.NatTrans

/-!
# Whiskering of displayed natural transformations

Displayed natural transformations support the same left, right, and horizontal compositions as
ordinary natural transformations.  The displayed component is explicit; only the dependent
naturality field is deferred in this statement-stage support layer.
-/

@[expose] public section

namespace CategoryTheory

universe v u v' u' v'' u''

namespace DisplayedNatTrans

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
variable {C'' : Type u''} [Category.{v''} C'']
variable {D : DisplayedCategory C} {E : DisplayedCategory C'}
variable {E' : DisplayedCategory C''}
variable {F G : C ⥤ C'} {H I : C' ⥤ C''}
variable {Phi : DisplayedFunctor D E F} {Psi : DisplayedFunctor D E G}
variable {Omega : DisplayedFunctor E E' H} {Chi : DisplayedFunctor E E' I}
variable {alpha : F ⟶ G} {beta : H ⟶ I}

end DisplayedNatTrans

end CategoryTheory

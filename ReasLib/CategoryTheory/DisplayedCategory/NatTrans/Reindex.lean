/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DisplayedCategory.NatTrans

/-!
# Reindex calculus for displayed natural transformations

The core natural-transformation leaf owns equality transport and compatibility with vertical
composition.  This leaf supplies the cancellation and injectivity interface used by downstream
normalization arguments.
-/

@[expose] public section

namespace CategoryTheory.DisplayedNatTrans

universe v u v' u'

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
variable {D : DisplayedCategory C} {E : DisplayedCategory C'}
variable {F G : C ⥤ C'} {Φ : DisplayedFunctor D E F} {Ψ : DisplayedFunctor D E G}

end CategoryTheory.DisplayedNatTrans

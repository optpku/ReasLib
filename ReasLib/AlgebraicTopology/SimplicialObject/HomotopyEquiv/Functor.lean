/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyEquiv

/-!
# Functoriality of simplicial homotopy equivalences

Applying a covariant functor degreewise preserves both structured simplicial homotopy
equivalences and their associated morphism property.
-/

@[expose] public section

open CategoryTheory

universe u v u' v'

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D]
variable {U V : SimplicialObject C}

namespace HomotopyEquiv

namespace whiskerRight

end whiskerRight

namespace app

end app

end HomotopyEquiv

namespace IsHomotopyEquivalence

end IsHomotopyEquivalence

end CategoryTheory.SimplicialObject

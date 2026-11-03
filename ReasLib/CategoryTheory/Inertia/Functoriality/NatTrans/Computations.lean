/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Inertia.Functoriality.NatTrans.Construction

/-!
# Computations for the natural-transformation action of inertia

This leaf exposes component, underlying-arrow, naturality, extensionality, local-functor, and
induced-isomorphism formulas without unfolding the concrete action.
-/

@[expose] public section

open CategoryTheory

universe uC vC uD vD

namespace CategoryTheory
namespace Inertia

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

end Inertia
end CategoryTheory

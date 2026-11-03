/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Representability
public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Functor.Constant

/-!
# Constant-object restriction of simplicial mapping presheaves

This module owns the restriction of a simplicial mapping presheaf to constant test objects. It is
independent of dimension bounds and of any limit-based representability criterion.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

universe vC uC uS

namespace CategoryTheory.SimplicialObject.internalHom

variable {C : Type uC} [Category.{vC} C]

section Definition

variable (U : SSet.{uS}) (T : SimplicialObject C)
variable [HasConstCopowers U C]

end Definition

section Restriction

variable (U : SSet.{uS}) (T : SimplicialObject C)
variable [HasCopowers U C]

end Restriction

end CategoryTheory.SimplicialObject.internalHom

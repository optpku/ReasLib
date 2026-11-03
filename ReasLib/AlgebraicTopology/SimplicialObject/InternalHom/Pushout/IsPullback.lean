/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Variance
public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.RepresentableBy.Variance
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.Tactic.CrossRefAttribute

/-!
# Internal hom sends pushouts to pullbacks

This leaf records the assumption-minimal categorical statement for simplicial internal hom.
The chosen comparison morphisms, explicit inverses, and target naturality API are layered in
`SimplicialObject.InternalHom.Pushout`.
-/

@[expose] public section

universe vC uC uS

namespace CategoryTheory.IsPushout

variable {C : Type uC} [Category.{vC} C]
variable {U V W P : SSet.{uS}} {a : U ⟶ V} {b : U ⟶ W}
variable {inl : V ⟶ P} {inr : W ⟶ P}

end CategoryTheory.IsPushout

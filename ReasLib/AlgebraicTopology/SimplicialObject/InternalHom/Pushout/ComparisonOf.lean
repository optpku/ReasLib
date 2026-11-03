/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Pushout
public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.RepresentableBy.Variance
public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Pushout.IsPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Explicit internal-hom comparisons for simplicial-set pushouts

This leaf owns the comparison, explicit inverse, and isomorphism for arbitrary representing
objects. Chosen internal-hom comparisons are specializations in `Pushout.Comparison`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe vC uC uS

namespace CategoryTheory.SimplicialObject.internalHom.pushout

variable {C : Type uC} [Category.{vC} C]
variable {U V W : SSet.{uS}} (a : U ⟶ V) (b : U ⟶ W)
variable [HasCopowers U C] [HasCopowers V C] [HasCopowers W C]
variable [HasCopowers (pushout a b) C]
variable {T : SimplicialObject C}
variable {MU MV MW MP : SimplicialObject C}
variable (RU : (presheaf U T).RepresentableBy MU)
variable (RV : (presheaf V T).RepresentableBy MV)
variable (RW : (presheaf W T).RepresentableBy MW)
variable (RP : (presheaf (CategoryTheory.Limits.pushout a b) T).RepresentableBy MP)

namespace comparisonOf

end comparisonOf

variable [HasPullback (precompOf a RU RV) (precompOf b RU RW)]

namespace comparisonOf

namespace inv

end inv

namespace inv

end inv

end comparisonOf

end CategoryTheory.SimplicialObject.internalHom.pushout

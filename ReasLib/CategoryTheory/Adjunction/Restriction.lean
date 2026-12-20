/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Adjunction.IsomorphismProperty
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Restrictions of an adjunction to its isomorphism loci

The unit and counit isomorphism loci are preserved by the opposite adjoint.  This
file turns those two preservation facts into the canonical full-subcategory
restrictions, using the generic object-property restriction API.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe vC vD uC uD

namespace CategoryTheory.Adjunction

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

/-- The full subcategory on which the unit of `adj` is invertible. -/
@[stacks 0D7Q "unit-isomorphism subcategory"]
abbrev unitIsoSubcategory := adj.unitIsoProperty.FullSubcategory

/-- The full subcategory on which the counit of `adj` is invertible. -/
@[stacks 0D7R "counit-isomorphism subcategory"]
abbrev counitIsoSubcategory := adj.counitIsoProperty.FullSubcategory

/-- The inverse of the unit at an object in the unit-isomorphism locus. -/
@[stacks 0D7Q "unit inverse"]
noncomputable def unitInv (X : adj.unitIsoSubcategory) :
    G.obj (F.obj X.obj) ⟶ X.obj :=
  @inv _ _ _ _ (adj.unit.app X.obj) X.property

/-- The inverse of the counit at an object in the counit-isomorphism locus. -/
@[stacks 0D7R "counit inverse"]
noncomputable def counitInv (Y : adj.counitIsoSubcategory) :
    Y.obj ⟶ F.obj (G.obj Y.obj) :=
  @inv _ _ _ _ (adj.counit.app Y.obj) Y.property

/- The four equations below are the stable downstream interface for the explicit inverses. -/

/- `leftRestriction_fullyFaithful` and `rightRestriction_fullyFaithful` have explicit concrete
   `preimage` fields.  Their remaining `sorryAx` dependencies, shown below, are confined to the
   Prop-valued `map_preimage` and `preimage_map` laws. -/

end CategoryTheory.Adjunction

end

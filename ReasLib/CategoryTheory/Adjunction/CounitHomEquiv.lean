/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Adjunction.IsomorphismProperty
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hom equivalences on the counit-isomorphism locus

An adjunction identifies maps out of `F.obj (G.obj K)` with maps out of `G.obj K`.  When the
counit at `K` is invertible, this gives a canonical equivalence with maps out of `K` itself.
The owner is phrased with the adjunction as the primary datum so that the two functors are inferred
instead of being repeated in every downstream statement.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe vC vD uC uD

namespace CategoryTheory.Adjunction

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

/-- Maps out of a counit-isomorphism object are transported through the adjunction. -/
@[stacks 0H0S "hom equivalence on the counit-isomorphism locus"]
noncomputable abbrev homEquiv_of_counitIso
    (K : D) (hK : adj.counitIsoProperty K) (M : D) :
    (K ⟶ M) ≃ (G.obj K ⟶ G.obj M) :=
  let _ : IsIso (adj.counit.app K) := hK
  (Iso.homCongr (asIso (adj.counit.app K)).symm (Iso.refl M)).trans
    (adj.homEquiv (G.obj K) M)

/-- The counit hom equivalence restricted to an object-property full subcategory. -/
@[stacks 0H0S "hom equivalence on a counit-isomorphism subcategory"]
noncomputable abbrev homEquiv_of_counitIsoOn
    (P : ObjectProperty D) (hP : P ≤ adj.counitIsoProperty)
    (K : P.FullSubcategory) (M : D) :
    (K.obj ⟶ M) ≃ (G.obj K.obj ⟶ G.obj M) :=
  adj.homEquiv_of_counitIso K.obj (hP K.obj K.property) M

end CategoryTheory.Adjunction

end

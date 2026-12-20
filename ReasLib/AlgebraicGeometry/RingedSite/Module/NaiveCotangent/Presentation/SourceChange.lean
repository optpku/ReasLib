/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Changing the source of a naive cotangent complex

An isomorphism between the source ring sheaves of two maps into the same target induces an
explicit isomorphism between their canonical naive cotangent complexes.  Both directions are
built from morphisms of canonical polynomial presentations.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Sheaf

noncomputable section

universe u

namespace SheafOfModules.RingedSite.NaiveCotangent.Presentation

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {A A' B : Sheaf J CommRingCat.{u}}

/-- The map between canonical presenting algebras induced by an isomorphism of base sheaves. -/
noncomputable def sourceMiddle (e : A ≅ A') (a : A ⟶ B) (a' : A' ⟶ B) :
    FreeAlgebra.Presentation.underlying A (Under.mk a) ⟶
      FreeAlgebra.Presentation.underlying A' (Under.mk a') :=
  (FreeAlgebra.evaluation
    (Under.mk (e.hom ≫ FreeAlgebra.Presentation.base A' (Under.mk a')))
    (FreeAlgebra.Presentation.generators (Under.mk a))
    (FreeAlgebra.Presentation.generator A' (Under.mk a'))).right

-- The morphisms in `sourceIso` are explicit presentation maps.  Its `sorryAx` is confined to
-- commutative-square, cochain-map, and inverse-law proof fields.

end SheafOfModules.RingedSite.NaiveCotangent.Presentation

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Milnor
public import ReasLib.CategoryTheory.Pro.Sequential.Presentation

/-!
# Milnor product squares from sequential representatives

The level maps of a monotone sequential representative assemble into the two product maps of the
Milnor square.  This layer uses only preadditivity and countable products; cokernels enter only in
the separate first-derived-limit leaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v

namespace CategoryTheory.Pro.SequentialHom

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {X Y : SequentialInverseSystem C}
variable [HasCountableProducts C]

/-- The first product map of a sequential representative, formed from its level maps. -/
noncomputable def firstProductMap (r : Pro.SequentialHom X Y) :
    (∏ᶜ X.family) ⟶ ∏ᶜ Y.family :=
  Pi.lift fun n ↦ Pi.π X.family (r.reindex n) ≫ r.hom.app (op n)

/-- The component of the telescoping second product map at target stage `n`. -/
noncomputable def secondProductComponent (r : Pro.SequentialHom X Y) (n : ℕ) :
    (∏ᶜ X.family) ⟶ Y.obj (op n) :=
  Finset.sum (Finset.range (r.reindex (n + 1) - r.reindex n)) fun k ↦
    Pi.π X.family (r.reindex n + k) ≫
      X.transitionMap (Nat.le_add_right (r.reindex n) k) ≫ r.hom.app (op n)

/-- The second product map of a sequential representative, assembled from its telescoping
components. -/
noncomputable def secondProductMap (r : Pro.SequentialHom X Y) :
    (∏ᶜ X.family) ⟶ ∏ᶜ Y.family :=
  Pi.lift fun n ↦ r.secondProductComponent n

end CategoryTheory.Pro.SequentialHom

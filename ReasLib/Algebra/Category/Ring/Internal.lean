/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# Functoriality of internal ring objects

This module lifts braided monoidal functors between cartesian monoidal categories to their
categories of internal ring objects.  In particular, every finite-product-preserving functor
acts canonically on internal rings once equipped with the canonical cartesian monoidal data.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.AddMonObj CategoryTheory.MonObj

noncomputable section

universe uC vC uD vD uE vE

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [CartesianMonoidalCategory C] [BraidedCategory C]
variable {D : Type uD} [Category.{vD} D] [CartesianMonoidalCategory D] [BraidedCategory D]
variable (F : C ⥤ D) [F.Braided]

/-- The additive-group structure on the image of an internal ring. -/
noncomputable abbrev mapRingAddGrpObj (R : RingObjCat C) : AddGrpObj (F.obj R.X) :=
  (F.mapAddGrp.obj ⟨R.X⟩).addGrp

/-- The multiplicative-monoid structure on the image of an internal ring. -/
noncomputable abbrev mapRingMonObj (R : RingObjCat C) : MonObj (F.obj R.X) :=
  (F.mapMon.obj ⟨R.X⟩).mon

/-- The addition on the image of an internal ring. -/
noncomputable abbrev mapRingAdd (R : RingObjCat C) :
    F.obj R.X ⊗ F.obj R.X ⟶ F.obj R.X :=
  @AddMonObj.add D _ _ _ (mapRingAddGrpObj F R).toAddMonObj

/-- The multiplication on the image of an internal ring. -/
noncomputable abbrev mapRingMul (R : RingObjCat C) :
    F.obj R.X ⊗ F.obj R.X ⟶ F.obj R.X :=
  @MonObj.mul D _ _ _ (mapRingMonObj F R)

namespace MapRing

variable {F G : C ⥤ D} [F.Braided] [G.Braided]

end MapRing

namespace MapRing

variable {F G : C ⥤ D} [F.Braided] [G.Braided]

end MapRing

namespace MapRingAdjunction

variable {F : C ⥤ D} [F.Braided] {G : D ⥤ C} [G.Braided]
variable (adj : F ⊣ G)

end MapRingAdjunction

namespace MapRing

end MapRing

namespace MapRing

variable {E : Type uE} [Category.{vE} E] [CartesianMonoidalCategory E] [BraidedCategory E]
variable (F : C ⥤ D) [F.Braided] (G : D ⥤ E) [G.Braided]

end MapRing

/-- The canonical braided structure on a composite, named so that comparison APIs can pass
the structures of the two factors explicitly without installing local instances. -/
noncomputable abbrev compositeBraided {E : Type uE} [Category.{vE} E]
    [CartesianMonoidalCategory E] [BraidedCategory E]
    (F : C ⥤ D) [F.Braided] (G : D ⥤ E) [G.Braided] : (F ⋙ G).Braided :=
  inferInstance

end CategoryTheory.Functor

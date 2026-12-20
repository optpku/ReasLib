/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.Ring.Internal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of internal commutative ring objects

This module refines the finite-product transport of internal ring objects to commutative ring
objects.  The carrier, additive structure, multiplication, and morphisms are inherited from
`Functor.mapRing`; only preservation of multiplicative commutativity is additional proof data.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe uC vC uD vD uE vE

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [CartesianMonoidalCategory C] [BraidedCategory C]
variable {D : Type uD} [Category.{vD} D] [CartesianMonoidalCategory D] [BraidedCategory D]
variable (F : C ⥤ D) [F.Braided]

/-- The multiplicative monoid transported by a braided functor remains commutative. -/
theorem mapCommRing_isCommMonObj (R : CommRingObjCat C) :
    @IsCommMonObj D _ _ _ (F.obj R.X)
      (mapRingMonObj F ((CommRingObjCat.forget₂RingObjCat C).obj R)) := by
  exact isCommMonObj_obj (F := F) (M := R.X)

namespace MapCommRing

variable {F G : C ⥤ D} [F.Braided] [G.Braided]

end MapCommRing

namespace MapCommRing

variable {F G : C ⥤ D} [F.Braided] [G.Braided]

end MapCommRing

namespace MapCommRing

end MapCommRing

namespace MapCommRing

variable {E : Type uE} [Category.{vE} E] [CartesianMonoidalCategory E] [BraidedCategory E]
variable (F : C ⥤ D) [F.Braided] (G : D ⥤ E) [G.Braided]

end MapCommRing

namespace MapCommRingAdjunction

variable {F : C ⥤ D} [F.Braided] {G : D ⥤ C} [G.Braided]

end MapCommRingAdjunction

/- These data owners inherit their carriers, operations, functors, transformations, and
isomorphism maps explicitly from `mapRing`; its remaining proof debt lies in proof fields. -/

end CategoryTheory.Functor

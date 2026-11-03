/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.PseudoCone.Construction

/-!
# Walking-cospan pseudocone computations

This leaf contains the field and generator readouts for the readable-to-generic and
generic-to-readable presentations. It introduces no construction or universal-property data.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory.PseudoPullbackCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z : B} {f : x ⟶ z} {g : y ⟶ z}

/- Proof strategy: unfold `toPseudoCone`, `PseudoCone.mk`, and `PseudoCone.pt`; the apex
projection then reduces definitionally. -/

/- Proof strategy: unfold `toPseudoCone` and the private vertex assembly, then select the left
walking-cospan vertex. -/

/- Proof strategy: unfold `toPseudoCone` and the private vertex assembly, then select the right
walking-cospan vertex. -/

/- Proof strategy: unfold `toPseudoCone` and the private vertex assembly, then select the central
walking-cospan vertex. -/

/- Proof strategy: unfold `toPseudoCone` and the private generator assembly, then select the
left generator. -/

/- Proof strategy: unfold `toPseudoCone` and the private generator assembly, then select the
right generator. The resulting cell has the orientation of `S.iso`. -/

/- Proof strategy: unfold `ofPseudoCone`; the apex is its first explicit constructor datum. -/

/- Proof strategy: unfold `ofPseudoCone`; the first projection is its second constructor datum. -/

/- Proof strategy: unfold `ofPseudoCone`; the second projection is its third constructor datum. -/

/- Proof strategy: unfold `ofPseudoCone`; the comparison is its fourth explicit constructor datum. -/

/- Proof strategy: apply `PseudoPullbackCone.ext`, use the apex and vertex computation lemmas,
then cancel the inserted left unitors around `S.iso`. -/

end Bicategory.PseudoPullbackCone

end CategoryTheory

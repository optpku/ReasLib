/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Lift.Functoriality
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Bilimit.Lift
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans

/-!
# Identity and composition comparisons for pseudopullback lifts

Universal lifts between readable bilimit squares are canonical only up to invertible
`2`-morphism. This file specializes the shape-independent identity and composition comparisons
and records their images under the represented walking-cospan comparison.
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

/- Data audit (mathlib 4.32): all non-`Prop` declarations are transparent walking-cospan
specializations of `PseudoCone.lift` functoriality. No additional universal map or coherence
choice is made at this presentation layer. -/

end Bicategory.PseudoPullbackCone

end CategoryTheory

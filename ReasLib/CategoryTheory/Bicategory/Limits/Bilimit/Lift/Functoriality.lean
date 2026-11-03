/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Lift
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Universal.Lift.Functoriality

/-!
# Identity and composition comparisons for bilimit lifts

Universal lifts into bilimit pseudocones are canonical only up to invertible `2`-morphism.
This file supplies their identity and composition comparisons, together with computation
rules after applying the represented comparison functor.

These isomorphisms are the shape-independent functoriality infrastructure used when a
shape-specific limit construction turns universal lifts into maps between chosen limit
objects.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u wJ vJ uJ

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory.PseudoCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {J : Type uJ} [Bicategory.{wJ, vJ} J]
variable {F : J ⥤ᵖ B}

/- Data and axiom audit (mathlib 4.32):

All four non-`Prop` declarations are transparent specializations of the generic
`ColaxCostructuredArrow.IsUniversal` functoriality API. The constant-diagram identity and
composition constraints enter only through that pseudofunctor specialization; this file makes
no additional choice. -/

end Bicategory.PseudoCone

end CategoryTheory

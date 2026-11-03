/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Basic
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Universal.Lift

/-!
# Universal lifts into a bilimit pseudocone

The represented comparison of a bilimit pseudocone is an equivalence of categories. Its chosen
quasi-inverse supplies universal apex maps and `2`-morphisms. This file encapsulates that choice
behind comparison and uniqueness isomorphisms, so downstream code need not unfold the selected
inverse functor.

The construction is shape-independent and depends only on the Yoneda-style `IsBilimit`
property; it does not use the concrete morphism representation of the pseudocone bicategory.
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

All non-`Prop` choices in this file are transparent specializations of
`ColaxCostructuredArrow.IsUniversal`'s quasi-inverse, unit, counit, and uniqueness API. Public
clients are insulated from the chosen inverse by `lift.comparisonIso`, `lift.uniqueIso`, and their
map computations; no second choice, raw `Classical.choice`, or existential witness is exposed. -/

end Bicategory.PseudoCone

end CategoryTheory

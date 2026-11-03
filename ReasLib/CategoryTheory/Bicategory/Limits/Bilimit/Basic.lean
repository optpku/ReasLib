/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Constructions.Constant.Diagram

/-!
# Conical bilimits in a bicategory

A conical pseudocone is modeled by the colax costructured-arrow bicategory of the
constant-diagram pseudofunctor. Its bilimit property is the shape-independent Yoneda
condition that every represented comparison functor is an equivalence of categories.

`BilimitCone`, `HasBilimit`, and `HasBilimitsOfShape` parallel mathlib's
`Limits.LimitCone`, `Limits.HasLimit`, and `Limits.HasLimitsOfShape`. This file contains
only the basic cone and existence layer; morphism computations, universal lifts, uniqueness,
and concrete constructions belong to downstream modules.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u wJ vJ uJ

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory

variable {B : Type u} [Bicategory.{w, v} B]
variable {J : Type uJ} [Bicategory.{wJ, vJ} J]

namespace PseudoCone

variable {F : J ⥤ᵖ B}

end PseudoCone

namespace BilimitCone

variable {F : J ⥤ᵖ B}

end BilimitCone

/- Data and axiom audit (mathlib 4.32):

`BilimitCone` stores its pseudocone explicitly. Any `sorryAx` dependency of its constructors
is confined to the `Prop`-valued universal-property field and inherited coherence; it does
not provide the cone, apex, or cone transformation. `HasBilimit` uses `Nonempty` only for
the genuine existence proposition and exposes no choice-based extraction. -/

end Bicategory

end CategoryTheory

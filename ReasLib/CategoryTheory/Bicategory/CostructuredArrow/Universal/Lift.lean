/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic

/-!
# Universal lifts for colax costructured arrows

A universal colax costructured arrow represents the functor `a ↦ (K.obj a ⟶ X)` up to
equivalence. The chosen inverse of each represented comparison supplies universal source maps and
`2`-morphisms. This file owns that shape-independent data and hides the choice behind unit,
counit, comparison, and uniqueness isomorphisms.

Specialized presentations, such as conical bilimits and pseudo-pullbacks, should expose readable
facades over this API rather than choose a second family of inverse functors.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe wA vA uA wC vC uC

namespace CategoryTheory

open Bicategory

namespace Bicategory.ColaxCostructuredArrow.IsUniversal

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {C : Type uC} [Bicategory.{wC, vC} C]
variable {K : A ⥤ᵖ C} {X : C}

namespace lift.functor

end lift.functor

namespace lift.functor

end lift.functor

namespace lift.uniqueIso

end lift.uniqueIso

/- Data and axiom audit (mathlib 4.32):

The non-`Prop` payload is obtained only from the selected inverse of an equivalence and its
unit/counit/preimage API. The audit may inherit `sorryAx` from `Prop`-valued bicategory,
pseudofunctor, and comma coherence fields in the current statement-stage support layer; no
semantic datum in this file is itself supplied by `sorry`. -/

end Bicategory.ColaxCostructuredArrow.IsUniversal

end CategoryTheory

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Pro.Representative
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Essential constancy of pro-system presentations

`Pro.HasValue` and its stage representatives live in `Pro.Representative`. This leaf relates
existence of a value to the presentation-level notion of an essentially constant cofiltered
diagram, without imposing unnecessary local-smallness assumptions.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe uC vC uD vD uI vI

namespace CategoryTheory

namespace Pro

variable {C : Type uC} [Category.{vC} C]

namespace HasValue

/-- Any two specified values of the same presentation are isomorphic. Given explicit
corepresentations, the canonical isomorphism is mathlib's
`Functor.CorepresentableBy.uniqueUpToIso`. -/
theorem nonempty_iso {I : Type uI} [Category.{vI} I] [Small.{vC} I]
    {F : I ⥤ C} {X Y : C} (hX : HasValue F X) (hY : HasValue F Y) :
    Nonempty (X ≅ Y) :=
  let ⟨eX⟩ := hX
  let ⟨eY⟩ := hY
  ⟨eX.uniqueUpToIso eY⟩

end HasValue

namespace IsCofiltered.IsEssentiallyConstant

end IsCofiltered.IsEssentiallyConstant

end Pro

end CategoryTheory

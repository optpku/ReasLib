/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Presentation
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Left
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Right
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Functor.Left
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Functor.Right
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Denominator
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Naturality.Left
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Naturality.Right

/-!
# Comparing Selected Presentations with Pointwise Derived Values

@stack 05S9

At a source-defined object, the selected essentially constant presentation and Mathlib's
canonical pointwise limit or colimit compute the same object. This leaf isolates that comparison
from adjunction-specific applications and exposes its component formulas.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']

namespace LeftDerived.DefinedAt

/-- The selected left-derived presentation is canonically isomorphic to the pointwise
left-derived value. -/
@[stacks 05S9 "selected presentation of a pointwise left-derived value"]
noncomputable def presentationIso
    {F : D ⥤ D'} {S : MorphismProperty D} {X : D}
    [hX : LeftDerived.DefinedAt F S X] :
    hX.presentation.pt ≅ LeftDerived.Value.obj F S X :=
  hX.isLimit.conePointUniqueUpToIso
    (limit.isLimit (StructuredArrow.proj (S.Q.obj X) S.Q ⋙ F))

end LeftDerived.DefinedAt

namespace RightDerived.DefinedAt

/-- The selected right-derived presentation is canonically isomorphic to the pointwise
right-derived value. -/
@[stacks 05S9 "selected presentation of a pointwise right-derived value"]
noncomputable def presentationIso
    {F : D ⥤ D'} {S : MorphismProperty D} {X : D}
    [hX : RightDerived.DefinedAt F S X] :
    hX.presentation.pt ≅ RightDerived.Value.obj F S X :=
  hX.isColimit.coconePointUniqueUpToIso
    (colimit.isColimit (CostructuredArrow.proj S.Q (S.Q.obj X) ⋙ F))

end RightDerived.DefinedAt

end CategoryTheory.Functor

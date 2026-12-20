/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Left
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of pointwise left-derived values

This leaf constructs the map on an individual pointwise left-derived value induced by a
natural transformation.  It records the raw limit-projection formula, the denominator-facing
formula, and naturality in the source object without assuming global pointwise definedness.
-/

@[expose] public section

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.LeftDerived.Value

open Limits

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]

/-- The map on the pointwise left-derived value at `X` induced by `τ : F ⟶ G`. -/
@[stacks 05SA "pointwise left-derived value of a natural transformation"]
noncomputable def mapNatTrans.component (S : MorphismProperty C) {F G : C ⥤ D}
    (τ : F ⟶ G) (X : C) [F.HasPointwiseLeftDerivedFunctorAt S X]
    [G.HasPointwiseLeftDerivedFunctorAt S X] : obj F S X ⟶ obj G S X :=
  limMap (Functor.whiskerLeft
    (StructuredArrow.proj (S.Q.obj X) S.Q) τ)

/-- The pointwise left-derived value isomorphism at `X` induced by `e : F ≅ G`. -/
@[stacks 05SA "pointwise left-derived value of a natural isomorphism"]
noncomputable def mapNatIso.component (S : MorphismProperty C) {F G : C ⥤ D}
    (e : F ≅ G) (X : C) [F.HasPointwiseLeftDerivedFunctorAt S X]
    [G.HasPointwiseLeftDerivedFunctorAt S X] : obj F S X ≅ obj G S X :=
  HasLimit.isoOfNatIso (isoWhiskerLeft
    (StructuredArrow.proj (S.Q.obj X) S.Q) e)

end CategoryTheory.Functor.LeftDerived.Value

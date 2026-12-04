/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/- Bounded chart/gluing construction for small étale base change.
   Public migration proposal; native validation remains a MAIN gate. -/
module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback.AdaptedCharts
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback.AdaptedGluing
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Limits.FinallySmall

/-!
# Filtered comma categories for small étale pullback

At an étale object over `T`, the pointwise left Kan extension along
the opposite of small étale base change for `T ⟶ S` is indexed by a
costructured-arrow category. This category is filtered because base
change preserves finite limits and hence is representably flat.

A comma object gives an arrow over `T` into a base-changed étale object.
The module extracts this arrow and converts adapted affine charts into
the family used to describe their union and overlaps.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Etale.PullbackBounds

namespace CommaFinallySmall

/-- The exact costructured-arrow category used by the pointwise Kan formula. -/
abbrev Comma (S T : Scheme.{u}) (f : T ⟶ S) (V : T.Etale) :=
  CostructuredArrow (Scheme.smallEtalePullback f).op (Opposite.op V)

/-- The adapter from the native pointwise chart family to the gluing family
used by `boundedCommaObject`.  Every scheme, open, code, and comparison map is
copied from the supplied adapted chart; no witness is selected here. -/
def asGluingFamily {S T U : Scheme.{u}} {f : T ⟶ S} {V : T.Etale}
    {g : U ⟶ S} [Etale g] (C : EtaleCommaInput f V g)
    (Q : AdaptedChartFamily (canonicalBaseAtlas S) C) :
    AdaptedGluing.Family (canonicalBaseAtlas S) C where
  W := fun x => (Q x).chartOpen
  affine := fun x => (Q x).chartAffine
  baseIndex := fun x => g.base ((commaInputProjection C).base x)
  code := fun x => (Q x).code
  theta := fun x => (Q x).modelIso
  overS := fun x => (Q x).model_overS
  containsProjection := fun x => (Q x).containsProjection

/-- The comma input induced by an arbitrary costructured-arrow object.  Its
second equation is exactly the opposite of the comma triangle; it is kept as a
Prop proof obligation rather than used to manufacture a map. -/
noncomputable def inputOfComma {S T : Scheme.{u}} {f : T ⟶ S} {V : T.Etale}
    (j : Comma S T f V) :
    @EtaleCommaInput S T f V j.left.unop.left j.left.unop.hom
      j.left.unop.prop := by
  letI : Etale j.left.unop.hom := j.left.unop.prop
  exact
    { h := j.hom.unop.left
      overT := MorphismProperty.Over.w j.hom.unop }

/-- Full comma filteredness follows from the actual native finite-limit
preservation of base change; this is not an additional geometric premise. -/
theorem commaIsFiltered {S T : Scheme.{u}} (f : T ⟶ S) (V : T.Etale) :
    IsFiltered (Comma S T f V) := by
  letI : PreservesFiniteLimits (Scheme.smallEtalePullback f) :=
    inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.pullback @Etale ⊤ f))
  letI : RepresentablyFlat (Scheme.smallEtalePullback f) :=
    flat_of_preservesFiniteLimits _
  exact inferInstanceAs
    (IsFiltered (CostructuredArrow (Scheme.smallEtalePullback f).op (Opposite.op V)))

end CommaFinallySmall

end AlgebraicGeometry.Scheme.Etale.PullbackBounds

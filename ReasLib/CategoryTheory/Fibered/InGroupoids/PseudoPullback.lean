/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Fibers
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Definition
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Construction
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Definition
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Composition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Functor.Equivalence.Choice
public import ReasLib.CategoryTheory.Functor.Equivalence.IsEquivalence.OfFaithful
import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
import ReasLib.CategoryTheory.Fibered.BasedCategory.Cospan.Basic.Core
import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Intrinsic
import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.Comparison
import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.CospanTransform
import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.Projection
import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.TwoCell
import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids
import Mathlib.Tactic.CrossRefAttribute

/-!
# Based pseudo-pullbacks of groupoid fibrations

Closure of `Functor.IsFibered.InGroupoids` under the explicit based pseudo-pullback model and
its two projections. The statements concern raw projections and based functors, without choosing
the full subbicategory of groupoid-fibred categories.
-/

@[expose] public section

universe u v uX vX uY vY uS vS

namespace CategoryTheory

open BasedCategory Bicategory ObjectProperty Functor IsHomLift
open scoped Bicategory BasedFunctor

variable {C : Type u} [Category.{v} C]

namespace BasedCategory.PseudoPullback

variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}

set_option backward.isDefEq.respectTransparency false in
/-- Transport strong cartesianness to the displayed base arrow of a lift. -/
private theorem stronglyCartesianAt
    {A : Type*} [Category A] (p : A ⥤ C) {a b : A} (φ : a ⟶ b)
    (h : p.IsStronglyCartesian (p.map φ) φ) {U V : C} (f : U ⟶ V)
    (hf : p.IsHomLift f φ) : p.IsStronglyCartesian f φ := by
  cases hf
  exact h

/- The inverse functor and unit are explicit; invertibility is transported without selecting
quasi-inverse data from the deferred `Fiber.comparison.isEquivalence` instance. -/

/- Proof strategy: use `BasedCategory.PseudoPullback.projectionIsFibered F G` for fibredness and
`Fiber.isGroupoid F.toBasedFunctor G.toBasedFunctor` on each standard fibre. -/

/- The preservation certificates use the original target's Cartesian field, upgraded by
mathlib's fibredness theorem. The bundled functors retain exactly `F` and `G`. -/

/- Proof strategy: lift an arrow through `Y.p`. Both its image under `G` and the image under `F`
of the given arrow of `X` are strongly cartesian, so uniqueness supplies the vertical comparison
isomorphism. The groupoid fibres of `Y.p` identify the fibres of `fst` as groupoids. -/

/- Proof strategy: use the symmetric construction, lifting through `X.p`; the groupoid fibres of
`X.p` give the fibres of `snd`. -/

/- Proof strategy: lift an arrow of `X` through `Y.p`. Every arrow of `S` is strongly cartesian,
so strong-cartesian uniqueness supplies the vertical comparison isomorphism needed for an object
and arrow of the pseudo-pullback. The groupoid fibres of `Y.p` give groupoid fibres of `fst`. -/

/- Proof strategy: symmetrically lift an arrow of `Y` through `X.p`, use strong-cartesian
uniqueness in `S` to transport the comparison isomorphism, and use the groupoid fibres of `X.p`
for the fibres of `snd`. -/

end BasedCategory.PseudoPullback

end CategoryTheory

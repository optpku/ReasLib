/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Cleavage
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Bicategory
public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Property
public import ReasLib.CategoryTheory.Fibered.VerticalMorphism
public import ReasLib.CategoryTheory.Limits.FiniteNonempty.Products
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
import Mathlib.CategoryTheory.Adjunction.Limits
public import ReasLib.CategoryTheory.Limits.FiniteNonempty.Preserves

/-!
# Pushforward of fibered categories

For a functor `u : C ⥤ D` and a fibered category `p : S ⥤ C`, the pushforward `u ₚ S` is the
localization of the 2-fibre product `u ₚₚ S` at strongly-cartesian vertical morphisms.
This construction is independent of any topology or stack condition.

## Main declarations

* `CategoryTheory.Functor.pushforwardSource` — the prelocalized category `u ₚₚ S`.
* `CategoryTheory.Functor.pushforwardFractions` — the inverted morphism property.
* `CategoryTheory.Functor.pushforward` — the localized category `u ₚ S`.
* `CategoryTheory.Functor.Pushforward.ProjectionChoice` — raw projection certification.
* `CategoryTheory.Functor.Pushforward.projection` — the projection induced by an explicit
  fraction-inversion proof.
* `CategoryTheory.Functor.pushforwardProjection` — the projection `u ₚ S ⥤ D`.
* `CategoryTheory.FiberedCategoryOver.Pushforward.ProjectionChoice` — bundled fibred
  projection certification.
* `CategoryTheory.FiberedCategoryOver.pushforward` — the explicitly certified bundled
  pushforward.
-/

@[expose] public section

universe uC uD uS vC vD vS

namespace CategoryTheory

open Limits

namespace Functor

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

/-- The prelocalized pushforward category `u ₚₚ S`, the 2-fibre product of the comma projection
with `p`. -/
@[stacks 04WG "prelocalized pushforward source"]
abbrev pushforwardSource (u : C ⥤ D) (p : S ⥤ C) :=
  CategoricalPullback (Comma.snd (𝟭 D) u) p

/-- Notation: `u ₚₚ p` for the prelocalized pushforward source. -/
scoped infixr:100 " ₚₚ " => pushforwardSource

open scoped _root_.CategoryTheory.Functor

namespace Pushforward

/-- The projection from the prelocalized pushforward source to `D`, obtained from the left
component of the comma category. -/
@[stacks 04WG "prelocalized pushforward source projection"]
abbrev sourceProjection (u : C ⥤ D) (p : S ⥤ C) :
    u ₚₚ p ⥤ D :=
  CategoricalPullback.π₁ (Comma.snd (𝟭 D) u) p ⋙ Comma.fst (𝟭 D) u

end Pushforward

/-- The morphism property on `u ₚₚ S` selecting vertical strongly-cartesian morphisms. -/
@[stacks 04WF "pushforward fraction class"]
def pushforwardFractions (u : C ⥤ D) (p : S ⥤ C) :
    MorphismProperty (u ₚₚ p) :=
  (Pushforward.sourceProjection u p).verticalMorphisms ⊓
    (IsStronglyCartesian.property p).inverseImage
      (CategoricalPullback.π₂ (Comma.snd (𝟭 D) u) p)

namespace pushforwardFractions

end pushforwardFractions

/-- Lemma 8.12.6 (tag 04WG): the localized pushforward category `u ₚ S`. -/
@[stacks 04WG "localized pushforward category"]
abbrev pushforward (u : C ⥤ D) (p : S ⥤ C) :=
  (pushforwardFractions u p).Localization

/-- Notation: `u ₚ p` for the localized pushforward. -/
scoped infixr:100 " ₚ " => pushforward

namespace Pushforward

/-- An explicit choice certifying that the prelocalized pushforward projection descends through
the localization. Keeping this proof as an input prevents an unfinished existence theorem from
entering the localized projection functor. -/
@[stacks 04WG "raw pushforward projection choice"]
structure ProjectionChoice (u : C ⥤ D) (p : S ⥤ C) : Prop where
  /-- The source projection inverts every pushforward fraction. -/
  inverts : (u.pushforwardFractions p).IsInvertedBy (sourceProjection u p)

attribute [stacks 04WF "raw pushforward projection inversion field"]
  Functor.Pushforward.ProjectionChoice.inverts
attribute [stacks 04WG "raw pushforward projection inversion field"]
  Functor.Pushforward.ProjectionChoice.inverts

/-- The projection from the localized pushforward induced by an explicit proof that the source
projection inverts the pushforward fractions. The inversion proof remains an input so
computational users can keep proof debt out of their concrete data. -/
@[stacks 04WG "localized pushforward projection"]
noncomputable def projection (u : C ⥤ D) (p : S ⥤ C)
    (h_inverts : (u.pushforwardFractions p).IsInvertedBy (sourceProjection u p)) :
    u ₚ p ⥤ D :=
  Localization.Construction.lift (sourceProjection u p) h_inverts

/-- The explicit pushforward projection is the canonical localization lifting of the source
projection. Registering this at its owner exposes the comparison isomorphism and its naturality
uniformly through `Localization.Lifting`. -/
@[stacks 04WG "localized pushforward projection lifting"]
noncomputable instance projection.lifting (u : C ⥤ D) (p : S ⥤ C)
    (h_inverts : (u.pushforwardFractions p).IsInvertedBy (sourceProjection u p)) :
    Localization.Lifting (u.pushforwardFractions p).Q (u.pushforwardFractions p)
      (sourceProjection u p) (projection u p h_inverts) :=
  Localization.liftingConstructionLift (sourceProjection u p) h_inverts

/-- The canonical localization-lifting isomorphism for an explicitly certified pushforward
projection.  This is the projection-level counterpart of `Functor.Pushforward.map.comparisonIso`;
unit and Hom constructions should reuse this owner instead of rebuilding `Localization.Lifting.iso`.
-/
@[stacks 04WG "localized pushforward projection comparison isomorphism"]
noncomputable abbrev projection.comparisonIso (u : C ⥤ D) (p : S ⥤ C)
    (h_inverts : (u.pushforwardFractions p).IsInvertedBy (sourceProjection u p)) :
    (u.pushforwardFractions p).Q ⋙ projection u p h_inverts ≅ sourceProjection u p :=
  Localization.Lifting.iso
    (u.pushforwardFractions p).Q (u.pushforwardFractions p)
    (sourceProjection u p) (projection u p h_inverts)

end Pushforward

/-- The projection from the localized pushforward to `D`, formed from an explicit inversion
choice. -/
@[stacks 04WG "chosen localized pushforward projection"]
noncomputable abbrev pushforwardProjection (u : C ⥤ D) (p : S ⥤ C)
    (h : Pushforward.ProjectionChoice u p) :
    u ₚ p ⥤ D :=
  Pushforward.projection u p h.inverts

end Functor

namespace Functor

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

end Functor

namespace FiberedCategoryOver

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]

namespace Pushforward

/-- The explicit projection choice needed to bundle a localized pushforward as a fibred
category. It records both fraction inversion and fibredness of the resulting projection. -/
@[stacks 04WG "bundled pushforward projection choice"]
structure ProjectionChoice (u : C ⥤ D) (X : FiberedCategoryOver C) : Prop where
  /-- The prelocalized projection inverts the pushforward fractions. -/
  inverts : (u.pushforwardFractions X.p).IsInvertedBy
    (Functor.Pushforward.sourceProjection u X.p)
  /-- The explicitly induced localized projection is fibered. -/
  isFibered : (Functor.Pushforward.projection u X.p inverts).IsFibered

attribute [stacks 04WG "bundled pushforward fraction inversion field"]
  FiberedCategoryOver.Pushforward.ProjectionChoice.inverts
attribute [stacks 04WG "bundled pushforward fibredness field"]
  FiberedCategoryOver.Pushforward.ProjectionChoice.isFibered

end Pushforward

/-- The bundled fibred category obtained from the localized pushforward projection supplied by an
explicit choice. -/
@[stacks 04WG "bundled pushforward fibred category"]
noncomputable abbrev pushforward (u : C ⥤ D) (X : FiberedCategoryOver C)
    (h : Pushforward.ProjectionChoice u X) :
    FiberedCategoryOver D :=
  @FiberedCategoryOver.ofFunctor _ _ _ _
    (Functor.Pushforward.projection u X.p h.inverts) h.isFibered

end FiberedCategoryOver

end CategoryTheory

-- Expected audit: `ProjectionChoice` is Prop-valued, while its constructor theorems carry only
-- proof debt. The projection data declarations depend on their explicit choice argument, not on
-- the unfinished theorem `sourceProjection.invertsFractions`.

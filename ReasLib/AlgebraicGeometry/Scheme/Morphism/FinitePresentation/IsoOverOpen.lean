/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Over

/-!
# Finite-presentation morphisms that are isomorphisms over an open

This leaf owns the slice subcategory of finite-presentation morphisms that
become isomorphisms after restriction to a specified open subset. Its
historical `pullback` compatibility functor assumes that the base-change
morphism is an isomorphism over that open. The unrestricted base-change and
open-restriction API lives in `IsoOverOpen.BaseChange`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

namespace Scheme.Hom

/-- A scheme morphism is of finite presentation and becomes an isomorphism after restriction to
an open subset of its target. -/
abbrev IsFinitePresentationIsoOverOpen
    {X S : Scheme.{u}} (f : X ⟶ S) (U : S.Opens) : Prop :=
  FinitePresentation f ∧ IsIso (f ∣_ U)

end Scheme.Hom

/-- The object property on `Over S` selecting finite-presentation morphisms that are
isomorphisms over the chosen open `U`. -/
abbrev finitePresentationIsoOverOpenProperty
    {S : Scheme.{u}} (U : S.Opens) : ObjectProperty (Over S) :=
  fun X ↦ X.hom.IsFinitePresentationIsoOverOpen U

/-- The full subcategory of schemes of finite presentation over `S` that are isomorphisms over
the chosen open `U`. -/
abbrev FinitePresentationIsoOverOpen
    {S : Scheme.{u}} (U : S.Opens) : Type (u + 1) :=
  (finitePresentationIsoOverOpenProperty U).FullSubcategory

namespace FinitePresentationIsoOverOpen

/-- The inclusion of `FinitePresentationIsoOverOpen U` into the ambient category `Over S`. -/
abbrev inclusion
    {S : Scheme.{u}} (U : S.Opens) : FinitePresentationIsoOverOpen U ⥤ Over S :=
  (finitePresentationIsoOverOpenProperty U).ι

end FinitePresentationIsoOverOpen

end AlgebraicGeometry

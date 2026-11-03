/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap42.Lemma_42_35_4_Additive

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u v w

namespace AlgebraicGeometry.BivariantClass

namespace OpenRestriction

/-- An open subscheme, regarded as a scheme over the same base. -/
abbrev over {S : Scheme.{u}} (X : Over S) (U : X.left.Opens) : Over S :=
  Over.mk (U.ι ≫ X.hom)

/-- The inclusion of an open subscheme as a morphism over the base. -/
def ι {S : Scheme.{u}} (X : Over S) (U : X.left.Opens) : over X U ⟶ X :=
  Over.homMk U.ι

/-- The pullback of an `S`-morphism, regarded as an `S`-scheme via its source projection. -/
abbrev baseChange
    {S : Scheme.{u}} {X Y Y' : Over S} (f : X ⟶ Y) (g : Y' ⟶ Y) : Over S :=
  Over.mk (pullback.snd g.left f.left ≫ X.hom)

/-- The source projection from the canonical base change. -/
def baseChangeToSource
    {S : Scheme.{u}} {X Y Y' : Over S} (f : X ⟶ Y) (g : Y' ⟶ Y) :
    baseChange f g ⟶ X :=
  Over.homMk (pullback.snd g.left f.left)

end OpenRestriction

end AlgebraicGeometry.BivariantClass


/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeOver

/-!
# Closed immersions and finite presentation on schemes over an algebraic space

Relative representability of morphisms of `Type (u + 1)` functors on `SchemeOver B`
with respect to `uliftYoneda`, with represented pullbacks required to be closed
immersions or morphisms of finite presentation of schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SchemeOver

variable {S : Scheme.{u}} {B : AlgebraicSpace S}

/-- A morphism of `Type (u + 1)` functors on schemes over `B` is a closed
immersion when it is relatively representable with respect to `uliftYoneda` and
every represented pullback is a closed immersion of schemes. -/
def IsClosedImmersion {F G : (SchemeOver B)ᵒᵖ ⥤ Type (u + 1)}
    (φ : F ⟶ G) : Prop :=
  let P : MorphismProperty (SchemeOver B) :=
    fun _ _ h ↦ AlgebraicGeometry.IsClosedImmersion h.left.left
  P.relative uliftYoneda.{u + 1} φ

/-- A morphism of `Type (u + 1)` functors on schemes over `B` is of finite
presentation when it is relatively representable with respect to `uliftYoneda`
and every represented pullback is locally of finite presentation, quasi-compact,
and quasi-separated as a morphism of schemes. -/
def IsFinitePresentation {F G : (SchemeOver B)ᵒᵖ ⥤ Type (u + 1)}
    (φ : F ⟶ G) : Prop :=
  let P : MorphismProperty (SchemeOver B) :=
    fun _ _ h ↦
      AlgebraicGeometry.LocallyOfFinitePresentation h.left.left ∧
        AlgebraicGeometry.QuasiCompact h.left.left ∧
        AlgebraicGeometry.QuasiSeparated h.left.left
  P.relative uliftYoneda.{u + 1} φ

end AlgebraicGeometry.AlgebraicSpace.SchemeOver

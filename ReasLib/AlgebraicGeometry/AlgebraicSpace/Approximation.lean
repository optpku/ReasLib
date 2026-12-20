/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.LocalIso
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Limits.IsLimit
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfBase
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Reasonable

/-!
# Quasi-compact absolutely quasi-separated approximations of algebraic spaces

Filtered étale-surjective approximations recover an algebraic space both as a colimit of
fppf sheaves and on sections over quasi-compact schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The diagram of sections of a diagram of algebraic spaces on a scheme `T` over `S`. -/
def sectionsDiagram {S : Scheme.{u}} {J : Type u} [Category J]
    (F : J ⥤ AlgebraicSpace S) (T : Over S) : J ⥤ Type u :=
  F ⋙ forgetToPresheaf ⋙ (evaluation (Over S)ᵒᵖ (Type u)).obj (op T)

/-- Evaluating `sectionsDiagram F T` at an index recovers the functor of points on `T`. -/
@[simp]
theorem sectionsDiagram_obj {S : Scheme.{u}} {J : Type u} [Category J]
    (F : J ⥤ AlgebraicSpace S) (T : Over S) (j : J) :
    (sectionsDiagram F T).obj j = (F.obj j).functorOfPoints.obj (op T) :=
  rfl

/-- The sections cocone of coprojections `ι` evaluated on a scheme `T` over `S`. -/
def sectionsCocone {S : Scheme.{u}} {J : Type u} [Category J] {X : AlgebraicSpace S}
    (F : J ⥤ AlgebraicSpace S) (ι : F ⟶ (Functor.const J).obj X) (T : Over S) :
    Cocone (sectionsDiagram F T) :=
  (forgetToPresheaf ⋙ (evaluation (Over S)ᵒᵖ (Type u)).obj (op T)).mapCocone
    (Cocone.mk X ι)

/-- The point of `sectionsCocone F ι T` is the functor of points of `X` on `T`. -/
@[simp]
theorem sectionsCocone_pt {S : Scheme.{u}} {J : Type u} [Category J] {X : AlgebraicSpace S}
    (F : J ⥤ AlgebraicSpace S) (ι : F ⟶ (Functor.const J).obj X) (T : Over S) :
    (sectionsCocone F ι T).pt = X.functorOfPoints.obj (op T) :=
  rfl

namespace IsQCQSEtaleApproximation

end IsQCQSEtaleApproximation

/-- A small filtered diagram of algebraic spaces with coprojections to `X` is a qcqs
local-isomorphism approximation if the objects are schemes and the transitions and coprojections
are local isomorphisms of schemes, in the representable sense on functors of points. -/
@[mk_iff]
structure IsQCQSLocalIsoApproximation {S : Scheme.{u}} {J : Type u} [SmallCategory J]
    [IsFiltered J] {X : AlgebraicSpace S} (F : J ⥤ AlgebraicSpace S)
    (ι : F ⟶ (Functor.const J).obj X) : Prop where
  /-- Each object of the diagram is a scheme. -/
  isScheme_obj (j : J) : IsScheme (F.obj j)
  /-- Transition morphisms are local isomorphisms of schemes, as representable morphisms of
  functors of points. -/
  isLocalIso_map {j j' : J} (f : j ⟶ j') :
    (MorphismProperty.over (@AlgebraicGeometry.IsLocalIso)).presheaf (F.map f)
  /-- Coprojections to `X` are local isomorphisms of schemes, as representable morphisms of
  functors of points. -/
  isLocalIso_ι (j : J) :
    (MorphismProperty.over (@AlgebraicGeometry.IsLocalIso)).presheaf (ι.app j)

namespace IsQCQSLocalIsoApproximation

/-- Assemble a qcqs local-isomorphism approximation from its named conditions. -/
def of {S : Scheme.{u}} {J : Type u} [SmallCategory J] [IsFiltered J]
    {X : AlgebraicSpace S} {F : J ⥤ AlgebraicSpace S}
    {ι : F ⟶ (Functor.const J).obj X}
    (isScheme_obj : ∀ j, IsScheme (F.obj j))
    (isLocalIso_map : ∀ {j j'} (f : j ⟶ j'),
      (MorphismProperty.over (@AlgebraicGeometry.IsLocalIso)).presheaf (F.map f))
    (isLocalIso_ι : ∀ j,
      (MorphismProperty.over (@AlgebraicGeometry.IsLocalIso)).presheaf (ι.app j)) :
    IsQCQSLocalIsoApproximation F ι where
  isScheme_obj := isScheme_obj
  isLocalIso_map := isLocalIso_map
  isLocalIso_ι := isLocalIso_ι

/-- A qcqs local-isomorphism approximation consists of schemes with local-isomorphism transitions
and coprojections. -/
theorem spec {S : Scheme.{u}} {J : Type u} [SmallCategory J] [IsFiltered J]
    {X : AlgebraicSpace S} (F : J ⥤ AlgebraicSpace S)
    (ι : F ⟶ (Functor.const J).obj X) (h : IsQCQSLocalIsoApproximation F ι) :
    (∀ j, IsScheme (F.obj j)) ∧
      (∀ {j j'} (f : j ⟶ j'),
        (MorphismProperty.over (@AlgebraicGeometry.IsLocalIso)).presheaf (F.map f)) ∧
        ∀ j, (MorphismProperty.over (@AlgebraicGeometry.IsLocalIso)).presheaf (ι.app j) :=
  ⟨h.isScheme_obj, h.isLocalIso_map, h.isLocalIso_ι⟩

end IsQCQSLocalIsoApproximation

end AlgebraicGeometry.AlgebraicSpace

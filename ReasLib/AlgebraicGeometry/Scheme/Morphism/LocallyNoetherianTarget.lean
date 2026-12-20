/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.OfObjectProperty
public import Mathlib.CategoryTheory.ObjectProperty.InheritedFromHom
public import ReasLib.AlgebraicGeometry.AffineScheme.StandardMorphisms
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import ReasLib.AlgebraicGeometry.Scheme.Cover.StandardFpqc
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Cover.StandardSmooth
public import ReasLib.AlgebraicGeometry.Scheme.Cover.StandardSyntomic.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic
public import Mathlib.RingTheory.Finiteness.Descent
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.Cover
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation

/-!
# Scheme morphisms with locally Noetherian target

`AlgebraicGeometry.LocallyNoetherianTarget` packages local Noetherianity of the
target as a morphism property on schemes. It applies to every morphism into a
scheme that admits an affine open cover by spectra of Noetherian rings.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- The property of a scheme morphism whose target is locally Noetherian. -/
def LocallyNoetherianTarget : MorphismProperty Scheme.{u} :=
  MorphismProperty.ofObjectProperty ⊤
    (IsLocallyNoetherian : ObjectProperty Scheme.{u})

namespace LocallyNoetherianTarget

end LocallyNoetherianTarget

end AlgebraicGeometry

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField.Closure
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

/-!
# Morphisms with locally Noetherian fibres

The morphism property `LocallyNoetherianFibers` requires the scheme-theoretic
fibre over each point of the target to be locally Noetherian. Each fibre is
taken over the spectrum of the residue field at that point.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- The property of a scheme morphism whose fibres are locally Noetherian. -/
def LocallyNoetherianFibers : MorphismProperty Scheme.{u} :=
  fun _ Y f ↦ ∀ y : Y, IsLocallyNoetherian (f.fiber y)

namespace LocallyNoetherianFibers

end LocallyNoetherianFibers

end AlgebraicGeometry

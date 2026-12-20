/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree.Pointwise
public import ReasLib.AlgebraicGeometry.Scheme.BaseChange.Basic

/-!
# Freeness at generic points of fibres

This module defines the subterminal functor recording the base changes on which a finite-type
quasicoherent module is free of a fixed rank near the generic point of every fibre.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Flattening

variable {X S : Scheme.{u}} (f : X ⟶ S) (ℱ : X.Modules) (p : ℕ)
variable [Smooth f] [GeometricallyIrreducible f] [ℱ.IsQuasicoherent] [ℱ.IsFiniteType]

/-- The base change of `ℱ` is free of rank `p` near the generic point of the fibre over every
point of `T`. -/
def IsFreeAtGenericPoints (T : Over S) : Prop :=
  ∀ t : T.left,
    SheafOfModules.IsFreeOfRankAt p (Scheme.Modules.baseChangeModule f T.hom ℱ)
      ((pullback.snd f T.hom).fiberι t (genericPoint ((pullback.snd f T.hom).fiber t)))

end AlgebraicGeometry.Scheme.Flattening

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.EssentialFiniteness
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Stalk
public import ReasLib.FieldTheory.GeometricRegularity

/-!
# Geometrically regular schemes at points

This leaf records the stalkwise finite-type field-extension formulation of
geometric regularity for locally Noetherian schemes over a field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {k : Type u} [Field k]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))

/-- A scheme morphism to the spectrum of a field is geometrically regular at `x` when every
point above `x` after every essentially finite-type field extension has a regular local ring. -/
class IsGeometricallyRegularAt (f : X ⟶ Spec (CommRingCat.of k)) (x : X) : Prop where
  /-- Every essentially finite-type field-extension base-change point above `x` has a regular
  local ring. -/
  isRegularLocalRing_stalk :
    ∀ (K : Type u) [Field K] [Algebra k K] [Algebra.EssFiniteType k K],
      ∀ x' : FieldExtension.baseChange k K f,
        FieldExtension.toSource k K f x' = x →
          IsRegularLocalRing ((FieldExtension.baseChange k K f).presheaf.stalk x')

namespace IsGeometricallyRegularAt

end IsGeometricallyRegularAt

/-- A scheme morphism to the spectrum of a field is geometrically regular when it is
geometrically regular at every point of its source. -/
class IsGeometricallyRegular (f : X ⟶ Spec (CommRingCat.of k)) : Prop where
  /-- Geometric regularity holds at every point of the source scheme. -/
  isGeometricallyRegularAt : ∀ x : X, IsGeometricallyRegularAt f x

/-- A geometrically regular scheme is geometrically regular at each point. -/
instance instIsGeometricallyRegularAt (x : X) [h : IsGeometricallyRegular f] :
    IsGeometricallyRegularAt f x :=
  h.isGeometricallyRegularAt x

end AlgebraicGeometry.Scheme.Hom

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import ReasLib.AlgebraicGeometry.GluedCrossedAxes.CoordinateRing
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType

/-!
# Gluing two affine crossed axes

Coordinate inversion identifies the punctured axes of two affine charts.
Their pushout is a separated scheme of finite type over the field, with two
distinct rational origins and a canonical structure morphism.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.GluedCrossedAxes

/-- The affine crossed axes `Spec (k[x, y] / (x * y))`. -/
def crossedAxes (k : Type u) [Field k] : Scheme.{u} :=
  Spec (.of (CoordinateRing k))

/-- The overlap scheme `Spec(C)`. -/
def overlap (k : Type u) [Field k] : Scheme.{u} :=
  Spec (.of (OverlapRing k))

/-- The structure morphism of one affine chart to `Spec k`. -/
def crossedAxesToBase (k : Type u) [Field k] :
    crossedAxes k ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (CoordinateRing k)))

end AlgebraicGeometry.GluedCrossedAxes

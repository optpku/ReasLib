/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.Sober
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheaf.Inclusion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Curve

variable {k : Type u} [Field k] (X T : SchemeOverField k)

/-- A closed subscheme of `X ×_k T` avoids every generic point of every fibre over `T`. -/
def avoidsGenericPointOnFibers (D : (pullback X.hom T.hom).IdealSheafData) : Prop :=
  ∀ t : T.left, ∀ η ∈ genericPoints ((pullback.snd X.hom T.hom).fiber t),
    η ∉ (D.comap ((pullback.snd X.hom T.hom).fiberι t)).support

end AlgebraicGeometry.Curve

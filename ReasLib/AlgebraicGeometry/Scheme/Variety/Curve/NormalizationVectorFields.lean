/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.KrullDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Normalization.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.Gorenstein
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import ReasLib.AlgebraicGeometry.Scheme.LocalRing.Completion
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.RingTheory.PowerSeries.Multicross
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.VectorFields

/-!
# Vector fields and normalization

For a scheme over a field with an `Algebraic` instance,
`normalizationExceptionalPoints` selects the closed points of its
normalization where the normalization map fails to induce an isomorphism
of local rings. The predicate `normalizationDerivationExtends` expresses
that a relative derivation on the normalization extends a relative
derivation on the original scheme. On each open of the original scheme,
applying the normalized derivation after pulling back a section agrees
with pulling back its derivative.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.Scheme.Hom
open SheafOfModules

noncomputable section

universe u

namespace AlgebraicGeometry.Curve

/-- The closed points of the normalization where the normalization morphism is not an isomorphism
on stalks. -/
def normalizationExceptionalPoints
    {k : Type u} [Field k] (X : SchemeOverField k) [Algebraic X] :
    Set (closedPoints (SchemeOverField.normalization X).left) :=
  let ν := X.left.normalizationTo
  {xν | ¬ IsIso (ν.stalkMap xν.1)}

/-- A normalized derivation extends a derivation on `X` when it commutes with the
normalization structure-sheaf map on every section. -/
def normalizationDerivationExtends
    {k : Type u} [Field k] (X : SchemeOverField k) [Algebraic X]
    (D : derivations X.hom.toShHom
      (SheafOfModules.unit X.left.ringCatSheaf : X.left.Modules))
    (D' : derivations (SchemeOverField.normalization X).hom.toShHom
      (SheafOfModules.unit
        (SchemeOverField.normalization X).left.ringCatSheaf :
        (SchemeOverField.normalization X).left.Modules)) : Prop :=
  let Y := X.left
  let ν := Y.normalizationTo
  let φ := ν.toRingCatSheafHom
  ∀ {U : (Opens Y)ᵒᵖ} (s : Y.presheaf.obj U),
    D'.d (φ.hom.app U s) = φ.hom.app U (D.d s)

end AlgebraicGeometry.Curve

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Complementary
public import ReasLib.AlgebraicGeometry.Scheme.Gorenstein
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Module.ClosedImmersion.Complementary
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ClosedImmersion.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Immersion
public import ReasLib.Topology.KrullDimension.Equidimensional
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Union

/-!
# Complementary closed subschemes in curve duality

This module collects the imports for studying a reduced equidimensional closed
subcurve of a proper reduced equidimensional Gorenstein curve. The exported
constructions include the scheme-theoretic closure of the open complement and the
ideal sheaves of its intersection with the subcurve. The union and intersection
imports relate their structure sheaves by a Mayer–Vietoris sequence.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.DerivedQCoh
open AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex
open AlgebraicGeometry.Scheme.Modules.ClosedImmersion
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k]
variable (X : SchemeOverField k)
variable [h_proper : IsProper X.hom]
variable [h_gorenstein : Gorenstein X.left]
variable [h_X_reduced : IsReduced X.left]
variable [h_X_equidimensional : TopologicalSpace.EquidimensionalSpace X.left]
variable (h_X_dimension : topologicalKrullDim X.left = 1)
variable {Y : Scheme.{u}} (i : Y ⟶ X.left)
variable [h_i_closed : IsClosedImmersion i]
variable [h_Y_reduced : IsReduced Y]
variable [h_Y_equidimensional : TopologicalSpace.EquidimensionalSpace Y]
variable (h_Y_dimension : topologicalKrullDim Y = 1)

include h_proper h_gorenstein h_X_reduced h_X_equidimensional h_X_dimension
  h_i_closed h_Y_reduced h_Y_equidimensional h_Y_dimension

end AlgebraicGeometry.Scheme

end

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.JacobsonSpace
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.FunctionFieldDegree
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.OpenFiniteEtale
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RamificationIndex
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Local
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# Punctured cubic covers of complex curves

A cubic cover with a single simple ramification point yields an étale surjection
that admits no pointed refinement by open immersions and finite étale morphisms.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry

namespace CubicEtaleCover

end CubicEtaleCover

end AlgebraicGeometry

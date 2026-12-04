/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Closure
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Lattice
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.OpenComplement
public import ReasLib.AlgebraicGeometry.Scheme.OverField.FiniteSeparableCoproduct
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Nodal
public import ReasLib.Topology.KrullDimension.Equidimensional

/-!
# Closed subschemes and nodal schemes over a field

This module re-exports tools for taking scheme-theoretic closures and working with
the ideal sheaves of closed subschemes and their open complements. It also exposes
equidimensionality, the pointwise condition for nodal schemes, and presentations of
schemes as disjoint unions of spectra of finite separable field extensions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField

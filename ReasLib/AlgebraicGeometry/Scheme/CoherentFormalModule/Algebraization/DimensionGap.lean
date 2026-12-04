/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.Local
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Intrinsic
public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay
public import ReasLib.RingTheory.Flatness.LocallyFree
public import ReasLib.Topology.KrullDimension.Equidimensional

/-!
# Dimension and local freeness in formal algebraization

This module gathers completion at points and restriction of coherent formal
modules with dualizing complexes and Cohen–Macaulay schemes. It also re-exports
local freeness of modules and equidimensionality, the condition that the
irreducible components have equal Krull dimension.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry
open TopologicalSpace
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

end AlgebraicGeometry.Scheme.CoherentFormalModules

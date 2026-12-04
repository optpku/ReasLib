/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.NormalizedSequence
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Alteration
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Resolution
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.LocallyNoetherian
public import ReasLib.AlgebraicGeometry.Scheme.Topology.RegularLocus
public import Mathlib.RingTheory.AdicCompletion.Basic
public import ReasLib.RingTheory.Normal.Local

/-!
# Imports for resolution of surfaces

This module re-exports resolutions and alterations of integral schemes,
together with the material for sequences of normalized blowups, normalization
of locally Noetherian schemes, and the regular and singular loci. It also
re-exports adic completion and normality for local rings.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable (Y : Scheme.{u}) [IsNoetherian Y] [IsIntegral Y]
variable (h_dimension : topologicalKrullDim Y = 2)

include h_dimension

end AlgebraicGeometry.Scheme

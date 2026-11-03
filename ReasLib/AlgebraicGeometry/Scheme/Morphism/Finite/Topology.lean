/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Operations
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Splitting
public import ReasLib.Topology.Maps.OpenQuotient
public import ReasLib.Topology.NowhereDense.FiniteUnion
public import ReasLib.Topology.NowhereDense.OpenCover

/-!
# Topological consequences of finite morphisms

This file records the behavior of nowhere dense closed subsets under finite
morphisms of schemes.
-/

@[expose] public section

open CategoryTheory
open scoped Topology

universe u

namespace AlgebraicGeometry.IsFinite

end AlgebraicGeometry.IsFinite

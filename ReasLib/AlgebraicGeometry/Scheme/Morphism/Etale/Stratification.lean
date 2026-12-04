/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Stratification.Partition
public import ReasLib.AlgebraicGeometry.Scheme.LocallyClosedReduction
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Topology.Constructible

/-!
# Imports for stratification of étale morphisms

This module re-exports finite and étale morphisms, constructible sets, and
partitions into locally closed subsets. It also exposes the reduced induced
scheme structure on a locally closed subset, obtained by equipping it
with the reduced closed subscheme structure inside an ambient open.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom

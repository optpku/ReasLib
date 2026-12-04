/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary
public import ReasLib.Topology.LocallyFinite.Image
public import ReasLib.Topology.Specialization.Dimension

/-!
# Quasi-compact morphisms and locally finite families

This module re-exports the theory of locally finite type and quasi-compact scheme morphisms,
along with universal catenarity. Its topology imports cover locally finite families and
dimension functions on specialization orders.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Topology

universe u v

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom

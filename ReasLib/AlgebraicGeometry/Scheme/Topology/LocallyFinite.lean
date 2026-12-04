/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Sets.Closeds
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary
public import ReasLib.Topology.Specialization.Dimension

/-!
# Locally finite families and dimension functions on schemes

This module re-exports the theory of locally finite families of subsets, where
each point has a neighbourhood meeting only finitely many members of the
family. It also makes available dimension functions for the specialization
order and universal catenarity for studying schemes locally of finite type.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u v

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Order.Setoid.Partition
public import Mathlib.Topology.Constructible
public import Mathlib.Topology.LocallyFinite
public import ReasLib.Topology.Constructible.LocallyClosed
public import ReasLib.Topology.Constructible.LocallyConstructible
public import ReasLib.Topology.ConstructibleTopology.Spectral

/-!
# Constructible subsets and the topology of schemes

This module re-exports the topology of constructible and locally constructible
sets, including the interfaces for locally closed sets and for the
constructible topology on spectral spaces. The scheme imports supply
quasi-separatedness, and the set-theoretic imports supply partitions and
locally finite families.
-/

@[expose] public section

open Topology
open scoped Set.Notation

universe u v

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {E : Set X}

end AlgebraicGeometry.Scheme

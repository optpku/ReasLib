/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Topology.Constructible

/-!
# Constructible subsets and inverse limits of schemes

This module brings together base change of diagrams over a fixed stage and
the topology of constructible subsets of schemes. The topology imports cover
locally closed sets, local constructibility, and the constructible topology
on spectral spaces.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

namespace AlgebraicGeometry.Scheme.Limit

end AlgebraicGeometry.Scheme.Limit

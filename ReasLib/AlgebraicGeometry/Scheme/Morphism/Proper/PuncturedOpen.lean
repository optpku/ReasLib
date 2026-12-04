/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.KrullDimension

/-!
# Proper morphisms and the topology of punctured opens

This module re-exports proper morphisms of schemes, Jacobson spaces, and
topological Krull dimension. These imports provide the closed-point density
and specialization-chain tools used to study open subsets of schemes.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Opens

end AlgebraicGeometry.Scheme.Opens

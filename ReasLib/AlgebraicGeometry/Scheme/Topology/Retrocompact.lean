/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.Topology.Constructible
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.FiniteType

@[expose] public section

/-!
# Retrocompact subsets of schemes

This file characterizes retrocompact subsets of schemes using affine open subsets.
-/

open Topology

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {E : Set X}

end AlgebraicGeometry.Scheme

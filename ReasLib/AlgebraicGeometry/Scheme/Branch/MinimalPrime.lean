/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Instances.ENat
public import ReasLib.AlgebraicGeometry.Scheme.Branch
public import ReasLib.RingTheory.LocalRing.MinimalPrime

/-!
# Branch numbers and minimal primes

This file decomposes the branch numbers at a scheme point into the branch
numbers of the quotients of its local ring by minimal prime ideals.
-/

@[expose] public section

open AlgebraicGeometry
open scoped BigOperators

universe u v w

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} (x : X)

end AlgebraicGeometry.Scheme

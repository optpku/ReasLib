/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import Mathlib.CategoryTheory.Galois.Topology
public import ReasLib.Topology.Algebra.OpenSubgroup
public import stacks_project.Chap58.Theorem_58_6_2_Fiber

@[expose] public section

open CategoryTheory
open CategoryTheory.PreGaloisCategory
open AlgebraicGeometry
open Topology

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [ConnectedSpace X] (xbar : GeometricPoint X)
    {Y : FiniteEtale X}

/- Definition 64.27.1 -/

end AlgebraicGeometry.Scheme

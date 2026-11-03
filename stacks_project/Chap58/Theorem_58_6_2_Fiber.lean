/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.FiniteEtale
public import stacks_project.Chap58.Lemma_58_5_5

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

universe u

/-- The geometric point obtained by postcomposing with a scheme morphism. -/
noncomputable abbrev geometricPointPostcomp {X Y : Scheme.{u}}
    (xbar : GeometricPoint X) (f : X ⟶ Y) : GeometricPoint Y :=
  GeometricPoint.map xbar f


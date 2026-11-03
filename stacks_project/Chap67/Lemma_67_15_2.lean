/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocalRing.Local
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.ResidueFiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.LocalGeneration
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Support.FiniteType

/-!
# Support of a finite-type quasi-coherent module on an algebraic space

A finite-type quasi-coherent `𝒪_X`-module has closed support on `|X|`. At a geometric point
the support criterion is equivalent to nonvanishing of the étale stalk and of the residue-field
fiber. Pullback along any morphism of algebraic spaces preserves finite type and pulls support
back along the induced map on points.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.AlgebraicSpace.Modules

universe u

/- Lemma 67.15.2. A finite-type quasi-coherent module has closed support; its support is
detected by geometric stalks and residue-field fibers and commutes with arbitrary pullback. -/


/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Cohomology.EulerCharacteristic
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Definition 72.17.1: for a field `k`, an algebraic space `X` proper over `k`, and a
coherent `𝒪_X`-module `F`, the Euler characteristic `χ(X, F)` is the integer
given by the signed finite sum of the dimensions of its cohomology groups. -/


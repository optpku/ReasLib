/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DirectedAffine.Limit
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DirectedAffine.Pullback
import StacksCheckRecall

/-!
# Lemma 70.4.1

A directed inverse system of algebraic spaces with affine transitions has an
inverse limit, affine projections, and fibre products commuting with the
directed limit over a cofinal tail.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open CategoryTheory.Limits (IsLimit)

universe u

/- Lemma 70.4.1: A directed inverse system of algebraic spaces with affine
transitions has an algebraic-space fppf limit, affine projections, and fibre
products commuting with the inverse limit over every cofinal tail. -/


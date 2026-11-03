/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.KeyFormula
import StacksCheckRecall

/-! # The key formula for meromorphic-section divisors on algebraic spaces -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory
open Function Set Topology
open AlgebraicGeometry.AlgebraicSpace.Hom
open AlgebraicGeometry.AlgebraicSpace.PrimeDivisor

universe u v

/- Lemma 82.20.1 (Key formula): the order-weighted divisor difference equals
the boundary of the henselian tame symbols, as cycles. -/

/- Key-formula terms on algebraic spaces: the order-weighted contribution of a prime divisor. -/


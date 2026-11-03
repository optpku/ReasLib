/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Algebra.Finite
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.QcAlgebraUnder

universe u

/- Lemma 70.9.6: let `S` be a scheme. Let `X` be a quasi-compact and quasi-separated algebraic
space over `S`. Let `A` be a finite quasi-coherent `𝒪_X`-algebra. Then `A` is a directed colimit
of finite and finitely presented quasi-coherent `𝒪_X`-algebras with surjective transition maps. -/


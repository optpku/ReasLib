/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap67.Lemma_67_13_1_Correspondence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Ideal
import StacksCheckRecall

/-! # Closed subspaces and quasi-coherent ideals

All clauses of Stacks 03MB reuse the public ideal owner. Closed subspaces
are compared up to isomorphism over their ambient space; inclusions reverse
the ideal order, and factorization is equivalent to ideal vanishing.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 67.13.1. Closed immersions have quasi-coherent pushforward structure
modules and kernel ideals; these ideals classify closed subspaces with reversed
inclusion and characterize factorization by vanishing. -/


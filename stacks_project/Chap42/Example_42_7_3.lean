/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary.DimensionOne
import ReasLib.RingTheory.Catenary.DimensionFunction.DimensionOne
import stacks_project.Chap29.Lemma_29_17_5
import stacks_project.Chap42.Situation_42_7_1

open AlgebraicGeometry

universe u

/- Example 42.7.3 (1): the spectrum of a one-dimensional Noetherian domain is universally
catenary. -/

/- Example 42.7.3 (2): on a one-dimensional domain, the quotient Krull dimension is zero
exactly at maximal points. -/

/- Example 42.7.3 (3): on a one-dimensional domain, the quotient Krull dimension is one
exactly at the generic point. -/

/- Example 42.7.3 (4): on a one-dimensional domain, the quotient Krull dimension is a
dimension function. -/

/- The integers give the illustrative one-dimensional domain. -/
#check
  (IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField : ringKrullDim ℤ = 1)

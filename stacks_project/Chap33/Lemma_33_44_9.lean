/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.CurveDegree
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

/- The effective Cartier divisor is finite over the base field. -/

/- The divisor degree is the dimension of its ring of global sections. -/

/- Lemma 33.44.9: twisting a rank-n locally free sheaf by an effective Cartier divisor adds
n times the divisor degree to its degree. -/

